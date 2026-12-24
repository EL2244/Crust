"""The bound under masks on the printed keys of small groups at 17 of 25, for a test that may read all hidden values (proofs/lower-bounds/whole-root.md, under Table 3).

Run:  python3 call_price_chains.py   (a few seconds)
The keys are those of Table 2 in proofs/glaze-group-keys.md, and the chain and the pads those of Corollary 2 in proofs/lower-bounds/masked-sharing.md, at its widths and the error 2^-64.
A coalition lacks the even shift of all copies whose sets lie among the parties that it misses. So two such directions have the budget of the parties that both miss as their product.
The pieces are real Gaussians, and the pair of deviations (1.41, 6.3) is hard by a heuristic, as in that file. Counts are lower bounds and are read rounded down.
"""
import sys
from itertools import combinations
from math import comb, sqrt

import numpy as np

from _group_keys import KEYS, Key, windows
from _masked_sharing import attempts, best_sharing, build, johnson, shift, spread, value

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


budget = lambda k, x: float(sum(comb(x, z) * k.omega[z] / k.alpha[z] for z in k.alpha))
def whole(k, inside):
    """On all copies of a small key: how far the directions are from being free of each view, and from the products that budget() gives."""
    names = [(Z, H) for z in k.alpha for Z in combinations(range(k.n), z) for H in windows(Z, k.h)]
    dev, w = np.array([sqrt(k.alpha[len(Z)]) for Z, H in names]), k.weights(k.t)
    xs = [set(x) for x in combinations(range(k.n), k.m)]
    psi = np.array([[inside(Z, H, x) for Z, H in names] for x in xs]) / dev
    sums = [dev * [float(sum(r.get(c, 0) for r in rests)) for c in names] for S in combinations(range(k.n), k.t) for rests in [[k.rest(i, S, w) for i in S]]]
    return max(abs(psi @ np.array(sums).T - 1).max(), max(abs(p @ q - budget(k, len(x & y))) for p, x in zip(psi, xs) for q, y in zip(psi, xs)))


small = [KEYS.get(c) or Key(*c) for c in ((4, 7, 2), (5, 8, 3), (7, 10, 2), (7, 10, 3))]
check("on whole keys each direction moves each sum of rests by one, and the products are the budgets", all(whole(k, lambda Z, H, x: set(Z) <= x) < 1e-9 for k in small))
check("control: a shift of all copies whose windows are unread fails this test", all(whole(k, lambda Z, H, x: set(H) <= x) > .01 for k in small))

T, N, EPS, MU1, MU = 17, 25, 2.0 ** -64, .005, .02
b0, W = shift(6.3, 1.41, 124000, 24500)
B, P = build(T, N, 2), johnson(T, N)[2]
S = {s: spread(T, N, B, MU1, MU, s) for s in (1.05, 1.1, 1.2)}
def counts(g, eps=EPS):
    """The first level with no pads and the chain value with pads, each with its count at b0 and at 0.86 b0."""
    d, e = (g @ P)[:2]
    F1 = ((T - 1) / (d - e) + 1 / (d + (T - 1) * e)) / T
    Fc, _, ev = value(g, T, B, MU1, MU)
    one = [attempts(T, F1, s * b0, W, eps, d / (d - e), 0, 1 / ((d - e) * T * F1), None) for s in (1, .86)]
    return F1, one, Fc, [attempts(T, Fc, s * b0, W, eps, (1 + MU1) * ev.max(), 1 - ev.sum() / T / Fc, ev.max() / ev.sum(), S) for s in (1, .86)]


x = counts(best_sharing(T, N)[1])
check("control: the best sharing returns the chain value %.2f and %.1f attempts of masked_sharing.py (2.04 and 45)" % (x[2], x[3][0]), abs(x[2] - 2.04) < .005 and abs(x[3][0] - 45) < .1)
print("groups of | budget | first level; attempts at b0 and 0.86 b0 | chain value; attempts | what the chain adds at b0 | factor of the key")
rows = {}
for h in (2, 3, 4):
    k = KEYS[T, N, h]
    g = np.linalg.solve(P.T, [budget(k, k.m - i) for i in range(k.m + 1)])
    rows[h] = F1, one, Fc, more = counts(g)
    assert g.min() > 0 and F1 < Fc < k.variance(T)
    print("  %d | %.4f | %.3f; %.1f, %.1f | %.3f; %.1f, %.1f | %.1f | %.3f" % (h, budget(k, k.m), F1, *one, Fc, *more, more[0] - one[0], k.variance(T)), flush=True)
check("the first level returns the counts of call_price_rests.py (35.7, 37.6 and 39.9) within 0.1", all(abs(rows[h][1][0] - a) < .1 for h, a in ((2, 35.7), (3, 37.6), (4, 39.9))))
check("the chain adds to the first level on each key", all(r[3][0] > r[1][0] + 1 for r in rows.values()))
check("control: at the error 2^-52 the chain on groups of four gives %.1f, under the first level at 2^-64" % counts(g, 2.0 ** -52)[3][0], counts(g, 2.0 ** -52)[3][0] < rows[4][1][0])
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
