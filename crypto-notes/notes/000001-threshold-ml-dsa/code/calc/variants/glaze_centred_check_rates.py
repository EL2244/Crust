#!/usr/bin/env python3
"""Run: python3 glaze_centred_check_rates.py   (needs cc, numpy and mpmath; up to 13 minutes on four cores)

How often KeyCheck of specs/glaze-centred.md passes on dealt keys with N = T, for sections 4 and 5 of
proofs/glaze-centred.md. Each of the seven centred rows takes 200,000 rests, and the program is
code/glaze/core/reference/key_check.c, which here prints no target and no kappa. The T pieces of a key are independent,
so a key passes with (1 - f)^T for the share f of rests that fail, and the error comes from the count of failures. With
the plain row of the same size a rest must pass at both rows. The control divides polynomial l by var2 at the same B. The
last lines change the smoothing constant to that of the other format, and count the rests on which the verdict changes.
These two take the first 40,000 rests of each row.
"""
import subprocess
import tempfile
from math import log2, sqrt
from multiprocessing import Pool

import numpy as np

from _glaze_centred_rests import C, NOTE, rests

PARTS, FEW, PART = 50, 10, 4000
ROWS = [no for no, r in C.TABLES.items() if r[4] == r[5] and r[10]]
PLAIN = {no: other for no in ROWS for other, r in C.TABLES.items() if r[1:7] == C.TABLES[no][1:7] and not r[10]}
SOURCE = (NOTE / "code/glaze/core/reference/key_check.c").read_text()
BUILDS = [[], [("12 * r->dev0 * r->dev0", "12 * r->dev2 * r->dev2")],
          [("4476; smooth = 1183", "4476; smooth = 941"), ("5490; smooth = 941", "5490; smooth = 1183")]]
FOLDER = tempfile.TemporaryDirectory()
for at, changes in enumerate(BUILDS):
    text = SOURCE
    for old, new in changes + [("if (r.reached >= 3) {", "if (0) {")]:
        assert text.count(old) == 1
        text = text.replace(old, new)
    subprocess.run(["cc", "-O2", "-o", f"{FOLDER.name}/{at}", "-x", "c", "-"], input=text, text=True, check=True)


def verdicts(build, no, x):
    done = subprocess.run([f"{FOLDER.name}/{build}", str(no), "1"], input=x.astype("<i4").tobytes(), capture_output=True, check=True)
    return np.array([line[:2] for line in done.stdout.splitlines()])


def part(job):
    """Failures at (K3), at (K4), at all tests, with the plain row and in the control, and verdicts turned each way."""
    no, seed = job
    x = rests(np.random.default_rng(77 * no + seed), no, PART)
    first = verdicts(0, no, x)
    ok = first == b"pa"
    both = ok & (verdicts(0, PLAIN[no], x) == b"pa") if no in PLAIN else ok
    narrow, other = (verdicts(build, no, x) == b"pa" if seed < FEW else ok for build in (1, 2))
    return [a.sum() for a in (first == b"K3", first == b"K4", ~ok, ~both, ~narrow & (seed < FEW), ok & ~other, other & ~ok)]


def key(failures, t, parts=PARTS):
    """The chance that a key passes, and its standard error."""
    f = failures / (parts * PART)
    return (1 - f) ** t, t * (1 - f) ** (t - 1) * sqrt(f * (1 - f) / (parts * PART))


if __name__ == "__main__":
    with Pool() as pool:
        done = pool.map(part, [(no, seed) for no in ROWS for seed in range(PARTS)], 1)
    counts = {no: np.sum(done[PARTS * at:PARTS * at + PARTS], 0) for at, no in enumerate(ROWS)}
    show = lambda pair: "%.4f +- %.4f" % pair
    print(f"row, format, T | failures of {PARTS * PART:,} rests at (K3), (K4), all | keys pass | plain row, failures, keys pass | control: failures of {FEW * PART:,}, keys pass")
    for no, c in counts.items():
        form, t = C.ROW[no][:2]
        plain = f"{PLAIN[no]}, {c[3]}, {show(key(c[3], t))}" if no in PLAIN else "none"
        print(f"{no}, {form}, {t} | {c[0]}, {c[1]}, {c[2]} | {show(key(c[2], t))} | {plain} | {c[4]}, {show(key(c[4], t, FEW))}")
    for text, column, rows in (("alone", 2, ROWS), ("with the plain row", 3, PLAIN), ("control, var2 on polynomial l", 4, ROWS)):
        passes = [key(counts[no][column], C.ROW[no][1], FEW if column == 4 else PARTS) for no in rows]
        print(f"{text}: keys pass {min(passes)[0]:.3f} to {max(passes)[0]:.3f}; log2 R at most {-log2(min(passes)[0]):.3f},"
              f" and {max(-log2(p - 3 * e) for p, e in passes):.3f} at three errors less")
    print(f"row | smoothing constant of the row, the other one | rests of {FEW * PART:,} that pass with the first alone, with the other alone")
    for no, c in counts.items():
        form = C.ROW[no][0]
        print(f"{no} | {C.FM[form][7]}, {C.FM[152 - form][7]} | {c[5]}, {c[6]}")
