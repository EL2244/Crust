# Two further cells of the bound, and the simple form of the theorem: its bits and its extractor time against the full
# form.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import *

A = six()
SH.append(((16, 8, 2), (0.1, 0.15, 0.75)))
for lab, nd, sig, kw in (
    ('one type, witnesses searched at 62 B', A[1:2], 62, dict(own=1, use=62)),
    ('seal, truncated', A, 32, dict(use=32, seal=1)),
):
    print(lab, sig, best(nd, sig, **kw), flush=True)
# the simple form with one node type and six-round leaves
N, c, F, rr, tt, ll, wb, K1, K2 = 8190, 2, 2, 6, 32, 20480, 1 + 2026 / 68, 64, 312
f = (
    lambda T: 1.5 * T * T / 2.0**256
    + c * T * (3 * 2**-106.82 + 324 * N * N / 2.0**128)
    + 12 * c * wb * (ll + N * (K1 + 1) * (K2 + 1) * (F + 3) * (rr + tt + 3)) * T * T / 2.0**255
)
lo, hi = 30, 130
for _ in range(30):
    x = (lo + hi) / 2
    lo, hi = (x, hi) if f(2.0**x) <= 0.5 else (lo, x)
print('simple form, bits', lo)
# extractor time of the full form over that of the simple form
import itertools

w = 0
for N, a, b, F, L, c in itertools.product(
    (6, 7, 100), (1, 2, 5, 64), (1, 2, 5, 312), (0, 1, 2, 3), (1, 2, 50), (1, 2, 4)
):
    n = 12 * N * (a + b + a * b)
    Q = 1
    w = max(w, (1 + Q * c * n + Q * max(c * n * F * L, L)) / (12 * c * N * (a + 1) * (b + 1) * (F + 2) * L * Q))
print('time ratio at most', w)
