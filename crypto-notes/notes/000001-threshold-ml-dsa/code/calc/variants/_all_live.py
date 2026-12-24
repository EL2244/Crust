"""The costs of the all-live signer as ../all-live/sessions.out prints them, by kind and T: attempts, kB sent and rounds.
FIT is the share of sums that fit the format, from the vectors of the crate."""
import re
from pathlib import Path

_lines = (Path(__file__).resolve().parents[1] / "all-live" / "sessions.out").read_text().splitlines()[:9]
PRINTED = {(x[1], int(x[2])): (float(x[3]), int(x[4]), float(x[5]))
           for x in (re.match(r"(\w+) (\d+) of .*: ([\d.]+) attempts.* sent (\d+) kB.* ([\d.]+) rounds", line) for line in _lines)}
SENT = {key: x[1] for key, x in PRINTED.items()}
_counts = (Path(__file__).resolve().parents[2] / "all-live" / "vectors" / "fit.txt").read_text()
FIT = {(kind, int(t)): int(x) / 4000 for kind, t, x in re.findall(r"^(\w+) (\d+) of \d+ = (\d+)$", _counts, re.M)}
