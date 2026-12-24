"""The bound of proofs/lower-bounds/reject-earned.md on finer steps of the widths: Table 1 (lines 6 to 8) and section 3.

Run: python3 earned_nearer_road_finer.py [--search]   (about two minutes on four cores)
Each line of part 2 of earned_nearer_road_end.out names the shape with the fewest bytes on its grid. From there a window moves to its least point until it gains under 0.002%,
in four passes of ever finer steps. On three widths and for all challenges, where there are several local minima, it also runs from further starts, with and without the first pass. It keeps to the ranges
of that grid, and on three widths it frees the centred row, which that grid holds at 65,000. A local search can only overstate a least value, and the verifier's share is the model's.
--search (about two core-hours) stores the end of each start in _earned_road_finer.txt. The plain run reads the bound again in the finest window around each best end, and repeats two searches.
Bound, model and prices of keys are those of earned_nearer_road_end.py.
"""
import os
import re
import sys
from ast import literal_eval
from functools import lru_cache
from itertools import product
from math import floor, log
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _earned_road_end as RD
from earned_nearer_road_end import bound
tops = RD.TOPS
from earned_wider_road import hint
RD.TOPS, RE, checks, STORE = tops, RD.RE, [], Path(__file__).with_name("_earned_road_finer.txt")      # that module sets a table of its own
RE.RL.solve3 = lru_cache(None)(RE.RL.solve3)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
# a shape is (s1, sa, sb, sc, m, m2, sr); for each place the least and largest value of the grid, and for each pass the step and the steps to each side
TWO = ((97000, 160000, (500, 6), (250, 4), (125, 4), (50, 4)), (26000, 66000, (500, 4), (250, 3), (125, 3), (50, 3)), (12000, 30000, (250, 4), (125, 3), (50, 3), (20, 3)), None,
       (13, 83, (2, 7), (1, 3), (1, 2), (1, 1)), None, (55000, 80000, (2500, 4), (625, 4), (250, 3), (100, 3)))
THREE = ((106000, 142000, (500, 6), (250, 4), (125, 4), (50, 4)), (44000, 60000, (500, 2), (250, 2), (125, 2), (50, 2)), (24000, 36000, (500, 2), (250, 2), (125, 2), (50, 2)),
         (12000, 22000, (500, 2), (250, 2), (100, 2), (40, 2)), (48, 76, (2, 2), (1, 2), (1, 1), (1, 1)), (7, 27, (1, 2), (1, 1), (1, 1), (1, 1)), (55000, 80000, (2500, 2), (625, 2), (250, 2), (100, 2)))
# further starts (sa, sb, sc, m, m2), by three widths and the peak
STARTS = {(False, 10): (), (False, 59): ((37000, 14000, 14000, 17, 0), (43500, 17250, 17250, 33, 0), (45000, 19000, 19000, 41, 0)),
          (True, 10): ((52000, 30000, 18250, 58, 17), (52000, 29500, 17500, 62, 17), (52500, 30250, 17750, 65, 19), (55000, 31250, 18250, 70, 19), (55000, 31500, 18000, 71, 20)),
          (True, 59): ((49000, 24500, 12000, 48, 7), (51000, 26000, 13000, 56, 9), (52000, 28000, 15000, 60, 12))}
def rows(shapes, lnj=log(65536), tau=59, pick=.457, fit=1.0, more=0.0, three=False):
    """The rows of front() in _earned_road_end.py, at these shapes."""
    out = []
    for firsts, sa, sb, sc, m, m2, sr in shapes:
        h = hint((87, lnj, round(fit*sa), round(fit*sb), round(fit*sc), m, m2, sr)); p = RE.RL.picked(h, pick)
        if h > .05: out += [(s1, sa, sb, m, sr, tau*1792/s1**2, tau*(256/sr**2 + 7*((256 - m)/sa**2 + (m - m2)/sb**2 + m2/sc**2)), tau/sc**2, min(1, p*box(s1) + more), sc, m2) for s1 in firsts]
    return np.array(out)
box = lru_cache(None)(lambda s1: RE.box(87, s1))
def window(at, three, turn):
    near = [None if r is None else sorted({min(max(x + i*r[2 + turn][0], r[0]), r[1]) for i in range(-r[2 + turn][1], r[2 + turn][1] + 1)}) for x, r in zip(at, THREE if three else TWO)]
    return [(near[0], sa, sb, sc or sb, m, m2, sr) for sa, sb, sc, m, m2, sr in product(near[1], near[2], near[3] or [0], near[4], near[5] or [0], near[6])]
def least(j, f, what):
    """The least attempts (what = 0) or kB (1) over the rows f, its shape, and the bytes of an attempt. For attempts the rows go in with equal bytes, and with their number in the first place."""
    g = f.copy()
    if not what: g[:, 0], g[:, [1, 2, 4, 9]], g[:, [3, 10]] = np.arange(len(f)), 1, 0
    RD.front = lambda **k: g; v = bound(j)
    return float(v[what]), tuple(map(int, v[3] if what else f[v[3][0], [0, 1, 2, 9, 3, 10, 4]])), float(v[2])
def near(x, turn=3): j, what, at = x; return least(j, rows(window(at, "three" in j[5], turn), **j[5]), what)
def search(x):
    j, what, at, first = x
    for turn in range(first, 4):
        best = (np.inf,)
        while True:
            got = near((j, what, at), turn); rest = got[1] == at or got[0] > (1 - 2e-5)*best[0]; best = min(best, got); at = best[1]
            if rest: break
    return best[:2]
def alone(x, **more): j, kB, at = x; return least((*j[:5], {**j[5], **more}), rows([([at[0]], *at[1:])], **{**j[5], **more}), 1)[0]/kB - 1
def wider(x): return alone(x, fit=1.02)
if __name__ == "__main__":
    line = re.compile(r"  (\w+), (two|level), factor ([\d.]+), (alike|unequal), peak (\d+) tau (.*): ([\d.]+); ([\d.]+); \d+; ([\d ]+);")
    B = [((m[1], m[2], float(m[3]), m[4], int(m[5]), literal_eval(m[6] or "{}")), float(m[7]), float(m[8]), tuple(map(int, m[9].split())))
         for m in map(line.match, Path(__file__).with_name("earned_nearer_road_end.out").read_text().splitlines()) if m]
    shown = lambda key, lv, m0, how, peak, k: m0 > 1 and (key != "wider" or (m0, peak) == (2.21, 10) and "pick" not in k) and (peak == 10 or k or (lv, how) == ("level", "alike")) and ("fit" not in k or (key, m0) == ("narrower", 2.21))
    counted = lambda key, lv, m0, how, peak, k: (key != "wider" and (how, peak) == ("alike", 10) and not k) or "fit" in k      # attempts are printed for these lines, and kB for all with no factor on hints
    C = [(j, what, x[what], x[2]) for j, *x in B if shown(*j) for what in (0, 1) if (counted(*j) if what == 0 else "fit" not in j[5])]
    RD.spread()
    if "--search" in sys.argv:
        J = [(j, what, *at) for j, what, _, a in C for at in [(a, 0)] + [((a[0], *s, 65000), first) for s in STARTS["three" in j[5], j[4]] for first in (0, 1)]]
        with Pool(len(os.sched_getaffinity(0))) as p: ends = p.map(search, J, 1)
        STORE.write_text("# python3 earned_nearer_road_finer.py --search: line, attempts (0) or kB (1), start, first pass, value and shape at the end\n" + "".join("%r\n" % ((*x, round(v, 4), at),) for x, (v, at) in zip(J, ends))); sys.exit(0)
    S = [literal_eval(x) for x in STORE.read_text().splitlines()[1:]]; ends = [sorted(s[4:] for s in S if s[:2] == c[:2]) for c in C]
    kB = [(j, v, at) for j, what, v, at in C if what]; far = (130000, 50000, 23000, 23000, 69, 0, 80000); again = next(s for s in S if "three" in s[0][5] and s[0][4] == 59)
    with Pool(4) as p:
        two = p.map_async(search, [(kB[1][0], 1, far, 0), again[:4]], 1)
        same, off, got = p.map(alone, kB, 1), p.map(wider, kB[:4], 1), p.map(near, [(c[0], c[1], e[0][1]) for c, e in zip(C, ends)], 1); two = two.get()
    check("at the shape of each line the rows made here return its kB, within %.2f%% on %d lines" % (100*max(map(abs, same)), len(same)), max(map(abs, same)) < 2e-3)
    check("control seen to fail: with the factor 1.02 on hints they lie %.1f%% over or more" % (100*min(off)), min(off) > .02)
    print("key, loss, factor, rests, peak, change: on the grid; least found; rounded down; bytes an attempt; shape; the highest end among the starts")
    for what in (0, 1):
        print(("attempts", "kB")[what])
        for (j, w, v, _), g, e in zip(C, got, ends):
            edge = any(r and x in r[:2] for x, r in zip(g[1], THREE if "three" in j[5] else TWO))
            if w == what: print("  %s, %s, %s, %s, %d tau %s: %.2f; %.3f; %d; %s%s%s%s" % (*j[:5], j[5] or "", v, g[0], floor(g[0]), "%.0f; " % g[2] if w else "", " ".join(map(str, g[1])), ", at an edge"*edge, "; %.3f of %d" % (e[-1][0], len(e)) if len(e) > 1 else ""))
    for peak in (10, 59):
        fall = [100*(1 - g[0]/c[2]) for c, g in zip(C, got) if c[0][4] == peak]; print("  at the peak %d tau the finer steps take off %.1f to %.1f%%" % (peak, min(fall), max(fall)))
    check("the finest window returns each stored value within 0.01%", all(abs(g[0]/e[0][0] - 1) < 1e-4 for g, e in zip(got, ends)))
    at = got[[c[:2] for c in C].index((kB[1][0], 1))][0]; x = near((kB[1][0], 1, far), 0)[0]
    check("from a far shape the search returns to %.2f kB, within 0.05%% of the second line" % two[0][0], abs(two[0][0]/at - 1) < 5e-4)
    check("control seen to fail: the first window alone gives %.2f" % x, x > 1.01*at)
    check("a stored search on three widths ends at the same place again (%.2f kB)" % two[1][0], two[1][1] == again[5])
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
