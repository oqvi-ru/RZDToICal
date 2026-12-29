import argparse
import email
import hashlib
import imaplib
import json
import logging
import os
import re
import sqlite3
import time
import traceback
import urllib.request
import uuid
from collections import deque
from datetime import datetime, timedelta, timezone
from email import policy
from email.utils import parseaddr
from io import BytesIO
from pathlib import Path

from pypdf import PdfReader

LOG = logging.getLogger("rail-calendar")
LOG_ALERTS = deque()


class TelegramLogHandler(logging.Handler):
    def emit(self, record):
        message = record.getMessage()
        # Delivery failures must not produce more messages for the same destination.
        if record.name == LOG.name and message.startswith(("Telegram delivery failed", "Notification cycle failed", "Mail cycle failed")):
            return
        # Library warnings can contain full calendar data on subsequent lines.
        message = message.splitlines()[0] if message else ""
        message = re.sub(r"https?://\S+", "[URL]", message)
        message = re.sub(r"\b\d{6,}:[A-Za-z0-9_-]+", "[token]", message)
        stamp = datetime.fromtimestamp(record.created, UTC).strftime("%Y-%m-%d %H:%M:%S UTC")
        level = "#Предупреждение" if record.levelno < logging.ERROR else "#ОшибкаЛога"
        key = record.name + ":" + message
        if record.name == LOG.name and message.startswith("Mail cycle failed"):
            key = "mail-cycle"
        fingerprint = hashlib.sha256(key.encode()).hexdigest()
        body = f"#Ошибка {level}\n{stamp}\n{record.name} · {record.levelname}\n{message[:2500]}"
        LOG_ALERTS.append((fingerprint, body))


def enqueue_log_alerts(db):
    interval = max(60, int(os.getenv("ERROR_ALERT_INTERVAL_SECONDS", "3600")))
    while LOG_ALERTS:
        fingerprint, body = LOG_ALERTS[0]
        now = time.time()
        with db:
            previous = db.execute("SELECT * FROM log_throttle WHERE fingerprint=?", (fingerprint,)).fetchone()
            if previous and now - previous["last_at"] < interval:
                db.execute("UPDATE log_throttle SET suppressed=suppressed+1 WHERE fingerprint=?", (fingerprint,))
            else:
                if previous and previous["suppressed"]:
                    body += f"\nПовторов за период: {previous['suppressed']}."
                db.execute("INSERT INTO outbox(id,body) VALUES (?,?)", ("log:" + uuid.uuid4().hex, body))
                db.execute("INSERT OR REPLACE INTO log_throttle VALUES (?,?,0)", (fingerprint, now))
        LOG_ALERTS.popleft()
KNOWN_ERRORS = {
    "Invalid UTC offset", "Missing station time zone",
    "Refund without an electronic ticket number", "Unrecognized purchase PDF layout",
    "Missing route", "Arrival must follow departure", "Duplicate calendar name",
    "Configured calendar not found", "Missing UIDVALIDITY", "Message unavailable",
    "IMAP operation failed",
}


class PurchaseLayoutError(ValueError):
    def __init__(self, missing):
        super().__init__("Unrecognized purchase PDF layout; missing: " + ", ".join(missing))


def diagnostic(exc):
    # Avoid logging exception text from external services or ticket contents.
    frames = traceback.extract_tb(exc.__traceback__)[-3:]
    location = " > ".join(f"{Path(f.filename).name}:{f.lineno} {f.name}" for f in frames)
    if isinstance(exc, PurchaseLayoutError):
        reason = str(exc)
    else:
        reason = str(exc) if type(exc) is ValueError and str(exc) in KNOWN_ERRORS else type(exc).__name__
    return f"{reason} [{location}]"


UTC = timezone.utc
DATE_TIME = re.compile(r"(\d{2}:\d{2})\s+(\d{2}\.\d{2}\.\d{4})")
REFUNDED = re.compile(r"Оформлен\s+возврат|E-ticket status\s+Refunded", re.I)
TICKET_LABEL = re.compile(
    r"ЭЛЕКТРОННЫЙ\s+БИЛЕТ\s+номер\s+(?:E-ticket number\s+)?(\d{14})(?!\d)", re.I
)
BARCODE_LINE = re.compile(
    r"(\d{1,4}[А-ЯЁA-Z]{0,2})\s+\d{2}\.\d{2}\.\d{4}\s+\d{2}:\d{2}"
    r"\s+(\d{2}[А-ЯЁA-Z]?)\s+(\d{1,3})\s+(.+?)\s+[А-ЯЁA-Z]{1,3}\s*\d{5,}"
)
TICKET_DETAIL_LINE = re.compile(
    r"(?m)^(\d{1,4}[А-ЯЁA-Z]{0,2}) +\d{2}\.\d{2}\.\d{4} +\d{2}:\d{2}"
    r" +(\d{2}[А-ЯЁA-Z]?) +(\d{1,3}) +([^\n]+)$"
)


def clean_text(text):
    # Some RZD PDFs paint the same text twice in adjacent text objects.
    lines = []
    for line in text.splitlines():
        line = " ".join(line.split())
        if line and (not lines or line != lines[-1]):
            lines.append(line)
    return "\n".join(lines)


def initials(name):
    words = re.findall(r"[А-ЯЁA-Z]+(?:-[А-ЯЁA-Z]+)*", name.upper())
    if not words:
        return ""
    if len(words) == 1:
        return words[0]
    return words[0] + " " + "".join(w[0] for w in words[1:])


def local_datetime(match, following):
    offset = re.search(r"UTC\s*([+−-])\s*(\d{1,2})(?::(\d{2}))?", following)
    if offset:
        hours, minutes = int(offset[2]), int(offset[3] or 0)
        if minutes >= 60 or hours > 14:
            raise ValueError("Invalid UTC offset")
        delta = timedelta(hours=hours, minutes=minutes)
        zone = timezone(delta if offset[1] == "+" else -delta)
    elif re.search(r"МСК|Москва", following, re.I):
        zone = timezone(timedelta(hours=3))
    else:
        raise ValueError("Missing station time zone")
    return datetime.strptime(match[2] + " " + match[1], "%d.%m.%Y %H:%M").replace(tzinfo=zone)


def visible_station(section, arrival=False):
    marker = re.search(r"Часовой пояс\s+(.+)", section, re.I | re.S)
    if not marker:
        return None
    value = marker[1]
    if arrival:
        boundary = re.search(r"\n(?:ПАСПОРТ|ПН\s|СВИДЕТЕЛЬСТВО|УДОСТОВЕРЕНИЕ)", value)
        if not boundary:
            return None
        value = value[:boundary.start()]
    lines = value.strip().splitlines()
    if not 1 <= len(lines) <= 3:
        return None
    if len(lines) > 1 and len(lines[0]) == 1:
        lines = [lines[0] + lines[1], *lines[2:]]
    station = " ".join(lines).strip()
    if len(station) > 80 or not re.fullmatch(r"[А-ЯЁа-яёA-Za-z0-9 ()-]+", station):
        return None
    return station


def purchase_details(text, barcode, dates):
    if barcode:
        route = re.split(r"\s+-\s+", barcode[4], maxsplit=1)
        if len(route) == 2:
            return barcode[1], barcode[2], barcode[3], route[0], route[1]
    for line in TICKET_DETAIL_LINE.finditer(text):
        route_text = re.split(r"\s+[А-ЯЁA-Z]{1,3}\s*\d{5,}", line[4], maxsplit=1)[0]
        route = re.split(r"\s+(?:-|→|->)\s+", route_text, maxsplit=1)
        if len(route) == 2 and all(route):
            return line[1], line[2], line[3], route[0], route[1]
    if len(dates) < 2:
        return None
    fields = re.search(
        r"ПОЕЗД\s+ВАГОН\s+МЕСТО\s+(\d{1,4}[А-ЯЁA-Z]{0,2})"
        r"\s+(\d{2}[А-ЯЁA-Z]?)\s+(\d{1,3})", text
    )
    if fields:
        origin = visible_station(text[dates[0].end():dates[1].start()])
        destination = visible_station(text[dates[1].end():], arrival=True)
        if origin and destination:
            return fields[1], fields[2], fields[3], origin, destination
    return None


def parse_page(text, subject=""):
    text = clean_text(text)
    if REFUNDED.search(text) or "возврат билета" in subject.lower():
        match = TICKET_LABEL.search(text)
        if not match:
            raise ValueError("Refund without an electronic ticket number")
        return {"kind": "refund", "ticket": match[1]}
    if "ЭЛЕКТРОННЫЙ БИЛЕТ" not in text.upper() or "КОНТРОЛЬНЫЙ КУПОН" not in text.upper():
        return None
    number = re.search(r"№\s*((?:\d ?){14})(?!\d)", text)
    barcode = BARCODE_LINE.search(text)
    passenger = re.search(r"(?:RUS|[A-Z]{3})\s+[МЖMF]\s+([А-ЯЁ-]+ [А-ЯЁ-]+)\s+([А-ЯЁ-]+)", text)
    dates = list(DATE_TIME.finditer(text))
    details = purchase_details(text, barcode, dates)
    missing = []
    if not number:
        missing.append("ticket_number")
    if not details:
        missing.append("route_train_car_seat")
    if not passenger:
        missing.append("passenger")
    if len(dates) < 2:
        missing.append("departure_arrival")
    if missing:
        raise PurchaseLayoutError(missing)
    departure = local_datetime(dates[0], text[dates[0].end():dates[1].start()])
    arrival = local_datetime(dates[1], text[dates[1].end():])
    if arrival <= departure:
        raise ValueError("Arrival must follow departure")
    return {
        "kind": "purchase", "ticket": re.sub(r"\s", "", number[1]),
        "passenger": passenger[1] + " " + passenger[2],
        "train": details[0], "car": details[1], "seat": details[2],
        "from": details[3], "to": details[4],
        "departure": departure.isoformat(), "arrival": arrival.isoformat(),
    }


def parse_pdf(data, subject):
    reader = PdfReader(BytesIO(data))
    result = []
    for page in reader.pages:
        item = parse_page(page.extract_text() or "", subject)
        if item:
            result.append(item)
    return result


def display_time(value):
    dt = datetime.fromisoformat(value)
    offset = dt.strftime("%z")
    label = "МСК" if offset == "+0300" else "UTC" + offset[:3] + ":" + offset[3:]
    return dt.strftime("%d.%m.%Y %H:%M") + " (" + label + ")"


def description(ticket):
    return "\n".join([
        "Пассажир: " + ticket["passenger"],
        "Дата отправления: " + display_time(ticket["departure"]),
        "Дата прибытия: " + display_time(ticket["arrival"]),
        "Номер поезда: " + ticket["train"],
        "Вагон: " + ticket["car"],
        "Место: " + ticket["seat"],
        "Номер билета: " + ticket["ticket"],
    ])


def title(ticket):
    return ticket["from"].title() + " → " + ticket["to"].title()


def event_uid(number):
    return "rzd-" + number + "@rail-calendar.local"


def database():
    path = Path(os.getenv("DATA_DIR", "/data"))
    path.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(path / "state.sqlite3")
    db.row_factory = sqlite3.Row
    db.executescript("""
        PRAGMA journal_mode=WAL;
        CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS messages (
            validity TEXT, uid INTEGER, attempts INTEGER DEFAULT 0, due REAL DEFAULT 0,
            done INTEGER DEFAULT 0, PRIMARY KEY(validity, uid));
        CREATE TABLE IF NOT EXISTS tickets (
            number TEXT PRIMARY KEY, state TEXT NOT NULL, calendar TEXT, data TEXT);
        CREATE TABLE IF NOT EXISTS outbox (
            id TEXT PRIMARY KEY, body TEXT NOT NULL, attempts INTEGER DEFAULT 0,
            due REAL DEFAULT 0, sent INTEGER DEFAULT 0);
        CREATE TABLE IF NOT EXISTS log_throttle (
            fingerprint TEXT PRIMARY KEY, last_at REAL NOT NULL, suppressed INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS error_messages (
            message_id INTEGER PRIMARY KEY, sent_at REAL NOT NULL);
    """)
    with db:
        if not meta_get(db, "log_throttle_v1"):
            # Retire old queued log alerts without touching ticket notifications.
            db.execute("UPDATE outbox SET sent=2 WHERE sent=0 AND id LIKE 'log:%'")
            meta_set(db, "log_throttle_v1", "1")
    return db


def meta_get(db, key):
    row = db.execute("SELECT value FROM meta WHERE key=?", (key,)).fetchone()
    return row[0] if row else None


def meta_set(db, key, value):
    db.execute("INSERT OR REPLACE INTO meta VALUES (?,?)", (key, str(value)))


def require_ok(result):
    status, data = result
    if status != "OK":
        raise RuntimeError("IMAP operation failed")
    return data


def discover(imap, db):
    folder = os.getenv("MAIL_FOLDER", "INBOX")
    require_ok(imap.select(folder, readonly=True))
    validity_data = imap.response("UIDVALIDITY")[1]
    if not validity_data or not validity_data[0]:
        raise RuntimeError("Missing UIDVALIDITY")
    validity = validity_data[0].decode()
    old_validity = meta_get(db, "validity")
    cursor = int(meta_get(db, "cursor") or 0) if validity == old_validity else 0
    if cursor:
        found = require_ok(imap.uid("search", None, "UID", str(cursor + 1) + ":*"))
    else:
        since = datetime.now(UTC) - timedelta(days=int(os.getenv("INITIAL_LOOKBACK_DAYS", "30")))
        found = require_ok(imap.uid("search", None, "SINCE", since.strftime("%d-%b-%Y")))
    uids = [int(x) for x in (found[0] or b"").split() if int(x) > cursor]
    with db:
        if validity != old_validity:
            db.execute("UPDATE messages SET done=1 WHERE validity<>?", (validity,))
        db.executemany("INSERT OR IGNORE INTO messages(validity,uid) VALUES (?,?)",
                       [(validity, uid) for uid in uids])
        meta_set(db, "validity", validity)
        meta_set(db, "cursor", max(uids, default=cursor))
    return validity


def fetch_message(imap, uid):
    data = require_ok(imap.uid("fetch", str(uid), "(BODY.PEEK[])"))
    for part in data:
        if isinstance(part, tuple):
            return email.message_from_bytes(part[1], policy=policy.default)
    raise RuntimeError("Message unavailable")


def message_items(message):
    address = parseaddr(str(message.get("From", "")))[1].lower()
    domain = address.rpartition("@")[2]
    allowed = [x.strip().lower().lstrip(".") for x in os.getenv("RZD_DOMAINS", "rzd.ru").split(",") if x.strip()]
    if not any(domain == x or domain.endswith("." + x) for x in allowed):
        return []
    subject = str(message.get("Subject", ""))
    items = []
    for part in message.walk():
        filename = (part.get_filename() or "").lower()
        if part.get_content_type() == "application/pdf" or filename.endswith(".pdf"):
            data = part.get_payload(decode=True)
            if data:
                items.extend(parse_pdf(data, subject))
    return items


class Calendars:
    def __init__(self):
        import caldav
        self.client = caldav.DAVClient(
            url="https://caldav.icloud.com/",
            username=os.environ["ICLOUD_EMAIL"],
            password=os.environ["ICLOUD_APP_PASSWORD"],
            timeout=60,
        )
        self.names = None

    def calendar(self, name):
        if self.names is None:
            self.names = {}
            for cal in self.client.principal().calendars():
                display = cal.get_display_name()
                if display in self.names:
                    raise ValueError("Duplicate calendar name")
                self.names[display] = cal
        if name not in self.names:
            other_name = os.getenv("OTHER_CALENDAR", "Чужие поездки")
            own_name = os.getenv("OWN_CALENDAR", "Поездки")
            if name != other_name or name == own_name:
                raise ValueError("Configured calendar not found")
            self.names[name] = self.client.principal().make_calendar(name=name)
        return self.names[name]

    @staticmethod
    def find(cal, number):
        from caldav.lib.error import NotFoundError
        try:
            return cal.get_event_by_uid(event_uid(number))
        except NotFoundError:
            return None

    def create(self, name, ticket):
        cal = self.calendar(name)
        if not self.find(cal, ticket["ticket"]):
            cal.add_event(
                uid=event_uid(ticket["ticket"]),
                summary=title(ticket),
                dtstart=datetime.fromisoformat(ticket["departure"]),
                dtend=datetime.fromisoformat(ticket["arrival"]),
                description=description(ticket),
                location=ticket["from"],
            )

    def delete(self, name, number):
        event = self.find(self.calendar(name), number)
        if event:
            event.delete()


def notification_tags(action, calendar):
    owner_tag = "#МоиБилеты" if calendar == os.getenv("OWN_CALENDAR", "Поездки") else "#ЧужиеБилеты"
    action_tag = "#Создано" if action == "created" else "#Возврат"
    return "#билет " + owner_tag + " " + action_tag


def notify_body(action, ticket, calendar):
    heading = "Создано событие" if action == "created" else "Удалено событие, так как билет возвращён"
    return notification_tags(action, calendar) + "\n" + heading + "\n" + title(ticket) + "\nКалендарь: " + calendar + "\n" + description(ticket)


def apply_item(db, calendars, item):
    number = item["ticket"]
    row = db.execute("SELECT * FROM tickets WHERE number=?", (number,)).fetchone()
    if item["kind"] == "purchase":
        if row and row["state"] in ("active", "refunding", "refunded"):
            return
        if row:
            ticket = json.loads(row["data"])
            name = row["calendar"]
        else:
            ticket = item
            own = initials(os.getenv("OWN_PASSENGER", "Софронов А.Д."))
            key = "OWN_CALENDAR" if initials(ticket["passenger"]) == own else "OTHER_CALENDAR"
            name = os.getenv(key, "Поездки" if key == "OWN_CALENDAR" else "Чужие поездки")
            with db:
                db.execute("INSERT INTO tickets VALUES (?,?,?,?)",
                           (number, "creating", name, json.dumps(ticket, ensure_ascii=False)))
        calendars.create(name, ticket)
        with db:
            db.execute("UPDATE tickets SET state='active' WHERE number=?", (number,))
            db.execute("INSERT OR IGNORE INTO outbox(id,body) VALUES (?,?)",
                       ("created:" + number, notify_body("created", ticket, name)))
    else:
        if row and row["state"] == "refunded":
            return
        if not row:
            # Remember refunds received before the purchase message.
            with db:
                db.execute("INSERT INTO tickets VALUES (?, 'refunded', NULL, NULL)", (number,))
            return
        ticket = json.loads(row["data"])
        name = row["calendar"]
        with db:
            db.execute("UPDATE tickets SET state='refunding' WHERE number=?", (number,))
        calendars.delete(name, number)
        with db:
            db.execute("UPDATE tickets SET state='refunded' WHERE number=?", (number,))
            db.execute("INSERT OR IGNORE INTO outbox(id,body) VALUES (?,?)",
                       ("deleted:" + number, notify_body("deleted", ticket, name)))


def retry_delay(attempts):
    return min(3600, 30 * (2 ** min(attempts, 7)))


def process_messages(imap, db, validity):
    rows = db.execute(
        "SELECT * FROM messages WHERE validity=? AND done=0 AND due<=? ORDER BY uid",
        (validity, time.time()),
    ).fetchall()
    calendars = None
    for row in rows:
        try:
            items = message_items(fetch_message(imap, row["uid"]))
            for item in items:
                if calendars is None:
                    calendars = Calendars()
                apply_item(db, calendars, item)
            with db:
                db.execute("UPDATE messages SET done=1 WHERE validity=? AND uid=?", (validity, row["uid"]))
        except Exception as exc:
            LOG.warning("Message UID %s failed (%s); retry scheduled", row["uid"], diagnostic(exc))
            with db:
                db.execute("UPDATE messages SET attempts=attempts+1,due=? WHERE validity=? AND uid=?",
                           (time.time() + retry_delay(row["attempts"]), validity, row["uid"]))


def send_notifications(db):
    token = os.environ["TELEGRAM_BOT_TOKEN"]
    chat_id = os.environ["TELEGRAM_CHAT_ID"]
    rows = db.execute("SELECT * FROM outbox WHERE sent=0 AND due<=? ORDER BY rowid", (time.time(),)).fetchall()
    for row in rows:
        try:
            body = row["body"]
            if row["id"].startswith(("created:", "deleted:")) and not body.startswith("#"):
                calendar_line = next((line for line in body.splitlines() if line.startswith("Календарь: ")), "")
                calendar = calendar_line.removeprefix("Календарь: ")
                action = "created" if row["id"].startswith("created:") else "deleted"
                body = notification_tags(action, calendar) + "\n" + body
            payload = json.dumps({"chat_id": chat_id, "text": body}).encode()
            request = urllib.request.Request(
                "https://api.telegram.org/bot" + token + "/sendMessage",
                data=payload, headers={"Content-Type": "application/json"}, method="POST",
            )
            with urllib.request.urlopen(request, timeout=30) as response:
                result = json.load(response)
                if not result.get("ok"):
                    raise RuntimeError("Telegram rejected message")
            with db:
                if body.startswith("#Ошибка") or body.startswith("#Восстановлено"):
                    db.execute("INSERT OR REPLACE INTO error_messages VALUES (?,?)",
                               (result["result"]["message_id"], time.time()))
                db.execute("UPDATE outbox SET sent=1 WHERE id=?", (row["id"],))
                if row["attempts"] and not row["id"].startswith("delivery:"):
                    db.execute("INSERT INTO outbox(id,body) VALUES (?,?)",
                               ("delivery:" + uuid.uuid4().hex,
                                f"#Ошибка\nДоставка в Telegram восстановлена. Неудачных попыток для сообщения: {row['attempts']}."))
        except Exception as exc:
            LOG.warning("Telegram delivery failed (%s); retry scheduled", type(exc).__name__)
            with db:
                db.execute("UPDATE outbox SET attempts=attempts+1,due=? WHERE id=?",
                           (time.time() + retry_delay(row["attempts"]), row["id"]))


def telegram_call(method, payload):
    token = os.environ["TELEGRAM_BOT_TOKEN"]
    request = urllib.request.Request(
        "https://api.telegram.org/bot" + token + "/" + method,
        data=json.dumps(payload).encode(),
        headers={"Content-Type": "application/json"}, method="POST",
    )
    with urllib.request.urlopen(request, timeout=20) as response:
        result = json.load(response)
    if not result.get("ok"):
        raise RuntimeError("Telegram rejected request")
    return result["result"]


def handle_commands(db):
    chat_id = os.environ["TELEGRAM_CHAT_ID"]
    offset = int(meta_get(db, "telegram_offset") or 0)
    updates = telegram_call("getUpdates", {"offset": offset, "timeout": 0, "allowed_updates": ["message"]})
    for update in updates:
        message = update.get("message", {})
        chat = message.get("chat", {})
        sender = message.get("from", {})
        command = (message.get("text") or "").split()
        if (str(chat.get("id")) == chat_id and chat.get("type") == "private"
                and str(sender.get("id")) == chat_id and command
                and command[0].split("@")[0] == "/clear_errors"):
            rows = db.execute("SELECT message_id,sent_at FROM error_messages").fetchall()
            removed = 0
            for row in rows:
                if time.time() - row["sent_at"] >= 48 * 3600:
                    continue
                try:
                    telegram_call("deleteMessage", {"chat_id": chat_id, "message_id": row["message_id"]})
                except Exception:
                    continue
                with db:
                    db.execute("DELETE FROM error_messages WHERE message_id=?", (row["message_id"],))
                removed += 1
            telegram_call("sendMessage", {"chat_id": chat_id, "text": f"Удалено уведомлений об ошибках: {removed}."})
        with db:
            meta_set(db, "telegram_offset", update["update_id"] + 1)


def sync_mail(db):
    imap = imaplib.IMAP4_SSL("imap.yandex.ru", 993, timeout=30)
    try:
        imap.login(os.environ["YANDEX_EMAIL"], os.environ["YANDEX_APP_PASSWORD"])
        validity = discover(imap, db)
        process_messages(imap, db, validity)
    finally:
        # A dropped connection during logout must not mark a completed sync failed.
        try:
            imap.logout()
        except (OSError, imaplib.IMAP4.error):
            try:
                imap.shutdown()
            except OSError:
                pass


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inspect-pdf", metavar="PATH", help="Print extracted ticket fields without connecting")
    args = parser.parse_args()
    if args.inspect_pdf:
        print(json.dumps(parse_pdf(Path(args.inspect_pdf).read_bytes(), ""), ensure_ascii=False, indent=2))
        return
    for key in ("YANDEX_EMAIL", "YANDEX_APP_PASSWORD", "ICLOUD_EMAIL", "ICLOUD_APP_PASSWORD",
                "TELEGRAM_BOT_TOKEN", "TELEGRAM_CHAT_ID"):
        if not os.getenv(key):
            raise SystemExit("Missing environment variable: " + key)
    db = database()
    handler = TelegramLogHandler(level=logging.WARNING)
    logging.getLogger().addHandler(handler)
    logging.captureWarnings(True)
    interval = max(30, int(os.getenv("POLL_SECONDS", "120")))
    mail_failures = int(meta_get(db, "mail_failures") or 0)
    mail_successes = 0
    while True:
        try:
            for attempt in range(2):
                try:
                    sync_mail(db)
                    break
                except (OSError, imaplib.IMAP4.abort):
                    if attempt:
                        raise
                    time.sleep(3)
            mail_successes += 1
            mail_failures = 0
            with db:
                meta_set(db, "mail_failures", 0)
            if mail_successes >= 2 and meta_get(db, "mail_alert_open") == "1":
                with db:
                    db.execute("INSERT INTO outbox(id,body) VALUES (?,?)",
                               ("recovery:" + uuid.uuid4().hex,
                                "#Восстановлено\nСоединение с Яндекс Почтой стабильно работает."))
                    meta_set(db, "mail_alert_open", 0)
        except Exception as exc:
            mail_failures += 1
            mail_successes = 0
            LOG.warning("Mail cycle failed (%s)", diagnostic(exc))
            with db:
                meta_set(db, "mail_failures", mail_failures)
                if mail_failures >= 3 and meta_get(db, "mail_alert_open") != "1":
                    db.execute("INSERT INTO outbox(id,body) VALUES (?,?)",
                               ("mail-outage:" + uuid.uuid4().hex,
                                "#Ошибка\nЯндекс Почта недоступна после трёх попыток. Сервис продолжит подключаться."))
                    meta_set(db, "mail_alert_open", 1)
        try:
            enqueue_log_alerts(db)
            send_notifications(db)
            handle_commands(db)
        except Exception as exc:
            LOG.warning("Notification cycle failed (%s)", type(exc).__name__)
        delay = max(interval, min(1800, 30 * 2 ** min(mail_failures, 6))) if mail_failures else interval
        time.sleep(delay)


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    main()
