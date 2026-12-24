"""The capped window: the printed rows of the tilted form, checked at their digits, and the small figures of the proof.

Run: python3 window_rows.py
"""
import importlib
import itertools as it
import sys
from functools import lru_cache
from math import comb, exp, lgamma, log, log1p, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "short-keys"))
dual_sum = importlib.import_module("_theta").dual_sum
q, checks = 8380417, []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
lse = lambda xs: max(xs) + log(sum(exp(x - max(xs)) for x in xs))
lch = lambda n, k: lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
om = lambda lam, d: log(1.002 * 16 / q) - lam * (d + 1) - log1p(-exp(-lam))
phi = lambda r, th: lse([lch(r, i) - r * log(2) + th * ((r - 2 * i) ** 2 - r) / 2 for i in range(r + 1)])
tail = lambda p: lse([lch(256, k) + k * log(p) + (256 - k) * log1p(-p) for k in range(49, 257)])
moment = lambda n, th, p: 49 * th / 2 if n == 1 else 49 * n * th / 2 + 256 * lse([lch(n, r) + r * log(p) + (n - r) * log1p(-p) + phi(r, th) for r in range(n + 1)]) - n * tail(p)
ripple = lambda r: 2 * sum(exp(-2 * pi * pi * r * r * j * j) for j in range(1, 6))

def k1(a2, lq, m, n0, dmax):
    """ln K_1, by a search over lambda_n and rho."""
    xi, terms = 3071 * log1p(1.002 * 16 * (dmax - m) / q), [0.0]
    for n in range(1, n0 + 1):
        f = lambda x: n * (log(512) + lq * log(2) + xi + om(x[0], m)) - lgamma(n + 1) + moment(n, a2 * a2 * x[0] ** 2, x[1]) if 0.01 < x[0] < 1 and 0.05 < x[1] < 0.4 else 1e9
        terms.append(min(minimize(f, [s * m / (49 * a2 * a2), 0.17], method="Nelder-Mead", options=dict(xatol=1e-6, fatol=1e-9)).fun for s in (0.4, 0.9)))
    return 6 * (lse(terms) - log(0.97))

@lru_cache(4)
def key_sums(a, lam):
    x = np.arange(-200, 201); w = np.exp(-x * x / (2 * a * a)); w /= w.sum(); keep = abs(x) <= int(5 * a)
    one = np.zeros(1 << 21); np.add.at(one, np.ceil((np.cosh(lam * x[keep]) - 1) * 512).astype(int), w[keep])
    return np.cumsum(np.fft.irfft(np.fft.rfft(one) ** 256, 1 << 21))

def key_passes(a, lam, chi):
    """A lower bound on the chance that a polynomial passes the key check (values rounded up on a grid)."""
    return key_sums(a, lam)[int((chi - 1) * 256 * 512)]

def stops(a2, lq, m, lam, chi, n0, dmax, r):
    LQ = lq * log(2)
    return [x / log(2) for x in (log(6) + (n0 + 1) * (LQ + log(512) + om(lam, m) + 49 * log(chi)) - lgamma(n0 + 2), log(3072) + LQ + om(lam, dmax) + 49 * log(chi),
                                 min(log(1.21) + LQ + lch(3072, r + 1) + (r + 1) * (om(l, m) + 320 * a2 * a2 * l * l) for l in np.linspace(0.005, 0.3, 600)))]

ROWS = [(5.14, 1.7, 5.195, 1.891, 23, 75, 0.428, 1.473, 16, 282), (4.03, 2.0, 4.101, 2.155, 24, 90, 0.396, 1.543, 15, 313), (2.77, 2.6, 2.876, 2.714, 25, 119, 0.297, 1.470, 13, 412),
        (2.01, 3.5, 2.164, 3.582, 26, 166, 0.264, 1.704, 12, 494), (1.75, 4.0, 1.934, 4.072, 26, 190, 0.234, 1.716, 12, 559)]
attempts = lambda m: 1 / (1 - (32 * m + 300) / q) ** 1536 / 0.976
good, over = True, []
print("margin | r | split | K_1 | three stops, log2 | key check | attempts | full life | log2 K_1 at twice the count")
for b1, b2, a1, a2, lq, m, lam, chi, n0, dmax in ROWS:
    r = [b * sqrt(a * a - b * b) / a for a, b in ((a1, b1), (a2, b2))]
    split = sum(n * log((1 + ripple(x)) / (1 - ripple(x))) for n, x in zip((1280, 1536), r))
    k, s, kp = exp(k1(a2, lq, m, n0, dmax)), stops(a2, lq, m, lam, chi, n0, dmax, 21), key_passes(a2, lam, chi)
    over.append(k1(a2, lq + 1, m, n0, dmax) / log(2))
    good &= min(r) >= 0.7445 and split <= 0.2 and k <= 1.45 and max(s) < -130 and kp >= 0.97
    print(f"{m} | {r[0]:.4f}, {r[1]:.4f} | {split:.3f} | {k:.3f} | {s[0]:.1f}, {s[1]:.1f}, {s[2]:.1f} | {kp:.3f} | {attempts(m):.2f} | {120000 ** 2 * (1 / a1 ** 2 - 1 / 4096) / 49e6:.1f} million | {over[-1]:.0f}", flush=True)
check("each row has r >= 0.7445, a split within e^0.2, K_1 <= 1.45, stops under 2^-130 and a key check that passes 97%", good)
check("control: twice the count costs 20 to 59 bits", round(min(over)) == 20 and round(max(over)) == 59)
check("control: one point off the margin 119 passes 1.45", exp(k1(2.714, 25, 118, 13, 412)) > 1.45)
check("the stock form takes %.2f attempts" % attempts(196), round(attempts(196), 1) == 3.4)
s = sqrt(24000 ** 2 - 4); th = dual_sum(s / sqrt(2), 600)
check("the mean of Theta at 25 makers is 2^%.1f" % th, -568 < th < -567)
coset = lambda r, sure: lch(1536, r) / log(2) + r * log2(q / 600 / sqrt(2 * pi)) - 5 * sure * log2(s / 2 * sqrt(2 * pi))
check("the dual sum for 21 places has a mean of 2^%.1f, and for 26 places 2^%.0f" % (coset(21, 13), coset(26, 10)), coset(21, 13) < -549 and -234 < coset(26, 10) < -232)
d = {0: 1}
for _ in range(49):
    n = {}
    for x, w in d.items():
        for y in range(-4, 5): n[x + y] = n.get(x + y, 0) + w
    d = n
rate = lambda m: log2(sum(w * (x - m) for x, w in d.items() if x > m)) - 49 * log2(9) + log2(3072 * 16 * 1.001 / q)
check("false lifts on a stock key per passing attempt: 2^%.2f with no margin, 2^%.1f at 88; over 2^24: 2^%.1f at 164, 2^%.1f at 193" % (rate(0), rate(88), rate(164) + 24, rate(193) + 24),
      round(2 ** -rate(0)) == 24 and -28 < rate(88) < -27 and rate(164) + 24 < -64 < rate(163) + 24 and rate(193) + 24 < -128 < rate(192) + 24)
def fits(a2, lq, m):
    for lam in (0.8 * m / (49 * a2 * a2), 0.9 * m / (49 * a2 * a2), m / (49 * a2 * a2)):
        chi = next(c / 200 for c in range(240, 500) if key_passes(a2, lam, c / 200) >= 0.97) if lam * 5 * a2 < 5.2 else None
        if chi is None: continue
        n0 = next(n for n in range(1, 60) if stops(a2, lq, m, lam, chi, n, 999, 26)[0] < -194); dm = next(x for x in range(m, 2000) if log(3072) + lq * log(2) + om(lam, x) + 49 * log(chi) < -194 * log(2))
        if stops(a2, lq, m, lam, chi, n0, dm, 26)[2] < -194 and k1(a2, lq, m, n0, dm) < log(1.45): return True
    return False
crowded = lambda a2, lq, m: stops(a2, lq, m, 0.3, 1.5, 1, 999, 26)[2]          # stop (c) reads neither the key check nor the counts
def least(a2, lq, m):
    """The first margin from m on at which fits finds all stops under 2^-194, with 26 in stop (c)."""
    m = next(x for x in range(m, 300) if crowded(a2, lq, x) < -194)
    return next(x for x in range(m, 300) if fits(a2, lq, x))
tight = [least(r[3], r[4], r[5]) for r in ROWS]
check("stops under 2^-194 at margins %s, which is %s points more and %s%% more attempts; control: 7 points more leave stop (c) at 2^%.1f and 2^%.1f on the last two rows"
      % (tight, [t - r[5] for t, r in zip(tight, ROWS)], [round(100 * (attempts(t) / attempts(r[5]) - 1), 1) for t, r in zip(tight, ROWS)], crowded(3.582, 26, 173), crowded(4.072, 26, 197)),
      crowded(3.582, 26, 173) > -194 and crowded(4.072, 26, 197) > -194 and tight == [79, 94, 126, 175, 204])
# the sampler for tilted challenges, on all supports of a small cube
n, dim, w, th, rho = 3, 5, 2, 0.7, 0.45
F = [np.mean([exp(th * (sum(x) ** 2 - k) / 2) for x in it.product((-1, 1), repeat=k)]) if k else 1.0 for k in range(n + 1)]
Y = lambda R: np.prod([F[sum(j in r for r in R)] for j in range(dim)])
subs = [frozenset(c) for k in range(dim + 1) for c in it.combinations(range(dim), k)]
P = lambda r: rho ** len(r) * (1 - rho) ** (dim - len(r))
up = sum(P(r) for r in subs if len(r) >= w)
ratio = [Y(S) / comb(dim, w) ** n * up ** n / sum(np.prod([P(r) / comb(len(r), w) for r in R]) * Y(R) for R in it.product(*[[r for r in subs if x <= r] for x in S])) for S in it.product([r for r in subs if len(r) == w], repeat=n)]
check("the bound times the sampler's mass covers the weight on all supports (largest ratio %.2f); control: without the tail factor it does not" % max(ratio), max(ratio) <= 1 < max(ratio) / up ** n)
print(f"{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
