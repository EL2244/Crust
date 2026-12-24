"""Numbers for proofs/lower-bounds/joint-seeds.md (bits per coordinate, rounded down).

Run:  python3 joint-seeds.py              prints the bounds and checks small cases
      python3 joint-seeds.py --controls   drops one term in each check; each must then fail
"""
import math
import sys

import numpy as np

from _joint_seeds import N, Q, gyre_nonce, pair
from _joint_seeds import seeds as theorem10

CONTROLS = "--controls" in sys.argv
BETA, G1 = 196, 2 ** 19
WP = 2 * (G1 - BETA) - 1
down = lambda x: math.floor(10 * x) / 10
seeds = lambda w, deficit: theorem10(w, deficit, charged=not CONTROLS)
def ranged(p, c, slack, vol): return N * math.log2(vol / (2 ** 20 + 1 + slack - vol * (p / (2 * c)) ** (1 / N))) - math.log2(2 * c / p)
def free(p, c): x = math.log(8 * c / p ** 2); return N * math.log2(N / (2 * math.e * (x + N / WP))) - math.log2(16 * c * c / p ** 3)

print("Theorem 10 at deficits 3, 10, 64:", [down(seeds(2 ** 20, d) / N) for d in (3, 10, 64)], "; bytes at 10:", int(seeds(2 ** 20, 10) / 8))
gyre = gyre_nonce()
print(f"  Gyre's nonce, {gyre[0]:,} points, deficit {gyre[1]:.2f}:", int(seeds(*gyre) / 8), "B")
k = pair(10)
print("packing:", [(n, f, int((n - 1) * k / (2 * (n - 2 * f) * f) / 8)) for n, f in ((25, 8), (100, 33))])
print("Theorem 11, Theorem 8:", [(down(free(.19, c) / N), down(ranged(.19, c, 4 * BETA, WP) / N)) for c in (2.2, 2 ** 20, 2 ** 64)])
print("plain reduction:", [down(ranged(.19, c, 8 * BETA, 2 ** 20) / N) for c in (2 ** 24, 2 ** 28, 2 ** 64)])
print("stock key:", int(2816 * math.log2(9)))
lo, hi = 200, 320
while hi - lo > 1:
    mid = (lo + hi) // 2
    lo, hi = (lo, mid) if seeds(2 ** 20, mid) <= 0 else (mid, hi)
empty = hi
w8 = (Q - 1) // 8 + 1
lack = N * 7 * (w8 - 1) / Q * math.log2(w8 / (w8 - 1))  # seven arcs have one point less than the eighth
dealer = (seeds(w8, lack) / N, pair(lack, w8) / N)
print("Theorem 10 is empty from deficit", empty, f"; a helper's 3 bits at w = (q-1)/8 + 1, deficit {lack:.4f}: Theorem 10, 7 ask", [math.floor(100 * x) / 100 for x in dealer])

rng, q, w = np.random.default_rng(1), 17, 4
ent = lambda p: float(-(p[p > 0] * np.log2(p[p > 0])).sum())
sig = {t: sum(abs(sum(np.exp(2j * np.pi * j * x / q) for x in range(w)) / w) ** t for j in range(q)) for t in (2, 3, 5, 10, 20)}
mask = np.array([[(a + b) % q < w for b in range(q)] for a in range(q)], float)
slack = 9.0
for _ in range(3000):
    c = rng.uniform(1, 12)
    p = mask * np.outer(np.exp(-((np.arange(q) - 8) / c) ** 2), np.exp(-((np.arange(q) - 10) / c) ** 2))
    p *= np.exp(rng.uniform(0, 1) * rng.normal(size=(q, q))); p /= p.sum()
    h12, h1, h2 = ent(p.ravel()), ent(p.sum(1)), ent(p.sum(0))
    lam = 2 * math.log2(w) - 2 * h12 + h1 + h2
    for t in sig: slack = min(slack, h1 + h2 - h12 - math.log2(q / (w * sig[t])) + (0 if CONTROLS else (t - 1) / 2 * lam))
ball = lambda m, r: sum(2 ** i * math.comb(m, i) * math.comb(r, i) for i in range(min(m, r) + 1))
checks = [slack >= -1e-9, empty == 252 and math.floor(100 * dealer[0]) / 100 == 2.99 and math.floor(dealer[1]) == 19, all(ball(m, r) <= (2 * (1 if CONTROLS else math.e) * (r + m) / m) ** m for m in (1, 2, 5, 20) for r in (0, 3, 100, 1000))]
print("small cases:", checks)
sys.exit(0 if (not any(checks) if CONTROLS else all(checks)) else 1)
