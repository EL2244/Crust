"""The bound of proofs/lower-bounds/reject-earned.md on ML-DSA-65's verifier, on finer steps of the widths: the paragraph on that verifier in section 3.

Run: python3 earned_wider_road_finer.py   (about six minutes on four cores)
Each line of earned_wider_road.out on ML-DSA-65 names its least shape on the grid. From there a window moves to its least point until it gains under 0.01%, in three passes of finer steps.
It may leave the upper ends of the grid, and keeps the narrowest width at 2,000 or more. Each line also runs from further starts, since the model of hints has many local minima. A local search can only overstate a least value.
Bytes are the fewest of that output. Bound, model of hints and prices of keys are those of earned_wider_road.py.
Controls: with no window the code returns each line of that output, a far start with no base returns to the first line, and its first window alone lies higher.
"""
import re
import sys
from ast import literal_eval
from functools import lru_cache
from itertools import product
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import earned_wider_road as R

checks, hint = [], lru_cache(None)(R.hint)
R.RE.RL.solve3 = lru_cache(None)(R.RE.RL.solve3)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
# a shape is (s1, sa, sb, sc, m, m2, sr); for each place the least and largest value, and for each pass the step and the steps to each side
TWO = ((97000, 172000, (1000, 3), (250, 3), (100, 2)), (26000, 80000, (1000, 2), (250, 2), (100, 2)), (2000, 40000, (500, 2), (125, 2), (50, 2)), None, (1, 100, (2, 2), (1, 2), (1, 1)), None, (55000, 110000, (2500, 2), (625, 2), (250, 2)))
THREE = (TWO[0], (26000, 80000, (1000, 2), (250, 2), (100, 1)), (2000, 46000, (1000, 2), (250, 2), (100, 1)), (2000, 30000, (1000, 1), (250, 1), (100, 1)), (3, 110, (3, 1), (1, 1), (1, 1)), (2, 50, (2, 1), (1, 1), (1, 1)), (55000, 110000, (2500, 1), (625, 1), (250, 1)))
# further starts (sa, sb, sc, m, m2), by grid and peak
STARTS = {("two", 490): ((48000, 23000, 23000, 34, 0), (54000, 25000, 25000, 41, 0)), ("two", 2304): ((52000, 24000, 24000, 38, 0), (50000, 12000, 12000, 20, 0), (54000, 2000, 2000, 30, 0), (62000, 2000, 2000, 40, 0)),
          ("three", 490): [(*x, sc, *y) for x in ((57000, 31000), (62000, 34000)) for sc in (2000, 9000, 16000) for y in ((46, 9), (58, 13))]}
# shapes of the grid that join each window, since the bound takes its tangent at a shape with no very narrow place
BASE = {"two": [x for x in R.GRID["two"] if 46000 <= x[2] <= 58000 and 21000 <= x[3] <= 27000 and 27 <= x[5] <= 48], "three": [x for x in R.GRID["three"] if x[2] >= 54000 and x[3] >= 28000 and x[4] >= 12000 and x[5] >= 48]}
def least(j, at, turn):
    """The least attempts and their shape in the window around at; with no turn, at this shape beside the base."""
    ranges = THREE if j[0] == "three" else TWO
    near = [[x] if r is None or turn is None else sorted({min(max(x + i*r[2 + turn][0], r[0]), r[1]) for i in range(-r[2 + turn][1], r[2 + turn][1] + 1)}) for x, r in zip(at, ranges)]
    R.GRID["near"] = [(65, R.J22, sa, sb, sc if m2 else sb, m, m2, sr) for sa, sb, sc, m, m2, sr in product(*near[1:]) if sa > sb and (not m2 or sb > sc and m > m2)] + BASE[j[0]]
    R.H["near"], R.FIRST["near"] = [hint(x) for x in R.GRID["near"]], sorted({*near[0], *range(130000, 148001, 3000)})
    v = R.bound(("near", *j[1:])); return float(v[0]), tuple(int(x) for x in v[5][:7]), float(v[5][7]), float(v[3])
def search(x):
    j, at = x
    for turn in range(3):
        best = (np.inf,)
        while True:
            got = least(j, at, turn); rest = got[1] == at or got[0] > (1 - 1e-4)*best[0]; best = min(best, got); at = best[1]
            if rest: break
    return best
def alone(x): return least(*x, None)[0]
if __name__ == "__main__":
    line = re.compile(r"  (two|three), (\(.*?\)), ([\d.]+), ([\d.]+), ([\d.]+), (\w+), (\d+), (\d+), ([\d.]+), yes: ([\d.]+); \d+; (\d+); ([\d ]+)$")
    B = [((m[1], literal_eval(m[2]), float(m[3]), float(m[4]), float(m[5]), m[6], int(m[7]), int(m[8]), {"0.46": .457, "2.39": 2.393}[m[9]], R.FLOORS), float(m[10]), int(m[11]), tuple(map(int, m[12].split())))
         for m in map(line.match, Path(__file__).with_name("earned_wider_road.out").read_text().splitlines()) if m]
    J = [(j, at) for j, _, _, a in B for at in [a] + [(a[0], *s, a[6]) for s in STARTS[j[0], j[6]]]]; far = (B[0][0], (148000, 44000, 28000, 28000, 55, 0, 80000)); BASE["none"] = []
    R.RD.spread()
    with Pool(4) as p: ends, same = p.map(search, J[::-1] + [(("none", *far[0][1:]), far[1])], 1), p.map(alone, [(j, a) for j, _, _, a in B], 1)
    print("grid, widths, bits lost, rests, peak, terms, gain of the pick: attempts on the grid; least found; MB; shape; the highest end among the starts")
    got = [sorted(e for (k, _), e in zip(J[::-1], ends) if k == j) for j, *_ in B]
    for (j, n, by, _), e in zip(B, got):
        edge = any(r and x in r[:2] for x, r in zip(e[0][1], THREE if j[0] == "three" else TWO))
        print("  %s, %s, %.1f, %s, %d, %d, %.2f: %.0f; %.0f; %.2f; %s%s%s" % (j[0], j[1], j[3], *j[5:9], n, e[0][0], e[0][0]*by/1e6, " ".join(map(str, e[0][1])), ", at an edge"*edge, "; %.0f of %d" % (e[-1][0], len(e)) if len(e) > 1 else ""))
    fall = [100 - 100*e[0][0]/b[1] for b, e in zip(B, got)]
    print("the finer steps take off %.1f to %.1f%%; on the first line M = (attempts x share)^(1/17) = %.2f" % (min(fall), max(fall), (got[0][0][0]*got[0][0][2])**(1/R.T)))
    check("w (a - 1) is over 2.1e6 in each line", all(e[0][3] > 2.1e6 for e in got))
    off = max(abs(x/b[1] - 1) for x, b in zip(same, B)); check("control: at the shape of each line the code returns its attempts, within %.1f%% on %d lines" % (100*off, len(B)), off < .01)
    check("control: from a far shape the search returns to %.0f attempts, within 0.2%% of the first line" % ends[-1][0], abs(ends[-1][0]/got[0][0][0] - 1) < 2e-3)
    x = least(("none", *far[0][1:]), far[1], 0)[0]; check("control seen to fail: its first window alone gives %.0f" % x, x > 1.05*got[0][0][0])
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
