"""Reads measured.txt: measured["name"] is a number, or a pair (low, high)."""
from pathlib import Path

measured = {}
for line in (Path(__file__).parent / "measured.txt").read_text().splitlines():
    if line and not line.startswith("#"):
        name, *values = line.split()
        values = tuple(float(v) for v in values)
        measured[name] = values[0] if len(values) == 1 else values
