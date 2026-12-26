#!/usr/bin/env python3
"""Keep a private copy of each complete, changed .env file."""
import os
import re
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

REQUIRED = (
    "YANDEX_EMAIL", "YANDEX_APP_PASSWORD", "ICLOUD_EMAIL",
    "ICLOUD_APP_PASSWORD", "TELEGRAM_BOT_TOKEN", "TELEGRAM_CHAT_ID",
)


def atomic_write(path, data):
    fd, temporary = tempfile.mkstemp(prefix=".tmp-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def main():
    source, directory = map(Path, sys.argv[1:3])
    if not source.is_file():
        return
    data = source.read_bytes()
    values = {}
    for line in data.decode("utf-8-sig").splitlines():
        match = re.match(r"^\s*(?:export\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)$", line)
        if match:
            value = match[2].strip()
            if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
                value = value[1:-1].strip()
            values[match[1]] = value
    if any(not values.get(key) for key in REQUIRED):
        return
    directory.mkdir(parents=True, exist_ok=True, mode=0o700)
    directory.chmod(0o700)
    latest = directory / "latest.env"
    if latest.exists() and latest.read_bytes() == data:
        return
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    atomic_write(directory / (stamp + ".env"), data)
    atomic_write(latest, data)


if __name__ == "__main__":
    main()
