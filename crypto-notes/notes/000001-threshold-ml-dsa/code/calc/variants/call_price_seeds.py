"""Control for keys on labelled draws with a flow for each honest set: whole matrices at 6 of 9.

Run:  python3 call_price_seeds.py              checks the claim on energy
      python3 call_price_seeds.py --controls   lets known draws carry flow; the check must then fail
_call_price_seeds_solver.cpp finds the value at 17 of 25.
A draw (Z, H) is known to H and hidden from a coalition if a seed K has H in K in x. The least energy of a unit flow on the subsets of x bounds the precision that the key keeps.
"""
import sys
from itertools import combinations
import numpy as np

CONTROLS = "--controls" in sys.argv
T, N = 6, 9
m = N - T + 1
rng = np.random.default_rng(1)
subs = lambda s, lo, hi: [frozenset(c) for k in range(lo, hi + 1) for c in combinations(sorted(s), k)]
seeds = [K for K in subs(range(N), 3, 4) if rng.random() < (.4 if len(K) == 3 else .2)]
exists = lambda H: len(H) <= 2 or any(H <= K for K in seeds)
hidden = lambda H, x: H <= x and (len(H) <= 2 or any(H <= K <= x for K in seeds))
draws = [(Z, H, rng.uniform(.2, 1), rng.uniform(-.2, .4, 5) if Z == H and len(Z) > 1 else np.zeros(5)) for Z in subs(range(N), 1, m) for H in subs(Z, 1, m) if exists(H)]


def weight(d, i, O):
    Z, H, _, g = d
    j = len(Z - O)
    return 0. if i not in H else 1. if j == 1 else g[j]


sd = np.sqrt([d[2] for d in draws])
total = lambda O: sum(np.array([weight(d, i, O) for d in draws]) for i in range(N) if i not in O) * sd
key = total(frozenset())
looks = np.array([key - total(O) for O in subs(range(N), m - 1, m - 1)])
worst, gap = 0, 0
for x in subs(range(N), m, m):
    hid = [k for k, d in enumerate(draws) if hidden(d[1], x)]
    L, a = looks[:, hid], key[hid]
    r = a - L.T @ np.linalg.lstsq(L.T, a, rcond=1e-10)[0]
    use = [k for k in range(len(draws)) if draws[k][0] <= x and (hidden(draws[k][1], x) or CONTROLS)]
    A = np.array([[sum(weight(draws[k], i, W) for i in x - W) * sd[k] for k in use] for W in subs(x, 0, m - 1)])
    q = np.linalg.lstsq(A, np.ones(len(A)), rcond=1e-12)[0]
    worst, gap = max(worst, 1 / (q @ q) / (r @ r)), max(gap, (q @ q) * (r @ r))
ok = worst <= 1 + 1e-7
print(("ok  " if ok else "FAIL"), "the key keeps at least one over the energy: largest ratio %.4f; the true variance exceeds it by at most the factor %.4f" % (worst, gap))
sys.exit(0 if ok != CONTROLS else 1)
