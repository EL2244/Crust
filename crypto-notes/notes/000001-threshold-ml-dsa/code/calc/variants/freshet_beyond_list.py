"""Freshet: bytes that a validator sends for a view beyond one vote of a list, as in section 14 of tour.md and in map.md.

Run: python3 freshet_beyond_list.py
The sum is the dealing for a view, the notarize vote and the finalize vote, less one stock signature. Each vote counts once, and the coordinator of the dealing does not count.
Counts are read from freshet.out and runs from benchmarks/rows/freshet.jsonl, at the four sizes where both have one key for 1,024 views.
"""
import json
import re
import sys
from pathlib import Path

HERE, SIZES = Path(__file__).resolve().parent, (4, 10, 25, 37)
text = (HERE / "freshet.out").read_text()
rows = [json.loads(x) for x in (HERE / "../../../benchmarks/rows/freshet.jsonl").read_text().splitlines()]


def counted(n):
    """Dealing, notarize vote, finalize vote, one vote of a list, finalization."""
    dealing = re.search(r"^%d \d+ \d+ 1024 1 \|.*\| (\d+)$" % n, text, re.M).group(1)
    notarize, finalize, whole, stock = re.search(r"^%d \| (\d+) (\d+) \d+ (\d+) \| (\d+) " % n, text, re.M).groups()
    return [int(x) for x in (dealing, notarize, finalize, stock, whole)]


def ran(n, what, **more):
    f = (n - 1) // 3
    return next(r["value"] for r in rows if r["what"] == what and r["setting"] == dict(t=n - f, n=n, f=f, **more))


beyond = lambda dealing, notarize, finalize, stock: dealing + notarize + finalize - stock
print("N | dealing, notarize vote, finalize vote, vote of a list | beyond one vote of a list: count; run; run with parcels sent directly | finalization: count; run (bytes)")
gaps, control = [], []
for n in SIZES:
    c = counted(n)
    votes = ran(n, "vote-bytes-notarize"), ran(n, "vote-bytes-finalize"), c[3]
    run, direct = (beyond(ran(n, "bytes-offline", views=1024, **k), *votes) for k in ({}, dict(parcels="direct")))
    print("%d | %d, %d, %d, %d | %d; %.0f; %.0f | %d; %d" % (n, *c[:4], beyond(*c[:4]), run, direct, c[4], ran(n, "cert-bytes")))
    gaps.append(max(abs(beyond(*c[:4]) - run), abs(c[4] - ran(n, "cert-bytes"))))
    control.append(abs(beyond(c[0], c[3], *c[2:4]) - run))
good = max(gaps) <= 1, min(control) > 100
print("ok  " if good[0] else "FAIL", "the counts meet the runs within one byte")
print("ok  " if good[1] else "FAIL", "control: with a bare signature as the notarize vote the counts miss by %d to %d bytes" % (min(control), max(control)))
sys.exit(0 if all(good) else 1)
