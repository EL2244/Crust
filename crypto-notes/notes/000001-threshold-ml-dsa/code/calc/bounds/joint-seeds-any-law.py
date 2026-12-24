"""Numbers for Theorem 10' of proofs/lower-bounds/joint-seeds.md (bounds are rounded down).

Run:  python3 joint-seeds-any-law.py              prints the bounds and checks small cases
      python3 joint-seeds-any-law.py --controls   drops one term in each check; each must then fail

Widths are those of specs/moulin-signing.md, parameter set small. A Gaussian coordinate has the
distribution mu(x) ~ exp(-x^2 / 2 sigma^2) on the centred residues.
"""
import math
import sys

import numpy as np

CONTROLS = "--controls" in sys.argv
Q = 8380417
P = 240 * Q * 2 ** 13 + 1
VAR_X, SCALES, DITHER, SIZES, PASS = 472433829120, (5, 20), (11432, 1810), (1280, 1536), 0.58
N = sum(SIZES)
WIDTHS = [math.sqrt(VAR_X) / (2 * g) for g in SCALES]
down = lambda x, k=1: math.floor(10 ** k * x) / 10 ** k
GRID = np.exp(np.linspace(math.log(2), math.log(1e9), 6000)).tolist()  # below a = 2 the term is negative (check 4)


def theta(t):
    """sum over all integers j of exp(-pi t j^2)"""
    if t < 1:
        return theta(1 / t) / math.sqrt(t)
    return 1 + 2 * sum(math.exp(-math.pi * t * j * j) for j in range(1, 8))


def term(sigma, a, q=Q):
    """log q - Renyi entropy of order u - log Sigma_a, for one coordinate with 1 << sigma << q"""
    u = 1 - 1 / a
    renyi = 0.5 * math.log2(2 * math.pi * sigma ** 2) - a / 2 * math.log1p(-1 / a) / math.log(2)
    return math.log2(q) - renyi - math.log2(theta(2 * math.pi * a * sigma ** 2 / (u * q * q)))


def exact(mu, a):
    """the same quantity from the definition, for a distribution on Z_q"""
    k = np.where(mu > 0, mu, 0.0) ** (1 - 1 / a)
    return math.log2(len(mu)) - a * math.log2(k.sum()) - math.log2(float((np.abs(np.fft.fft(k / k.sum())) ** a).sum()))


def bound(widths, deficit):
    """one width: the first 1,280 coordinates; two widths: all 2,816"""
    return max(sum(n * term(s, a) for n, s in zip(SIZES, widths)) - (a - 1) * deficit for a in GRID)


def trivial(widths):
    lo, hi = 64, N
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if bound(widths, mid) <= 0 else (mid, hi)
    return hi


def gauss_shares(lam):
    """information between two jointly Gaussian shares that each leave a deficit of lam bits per coordinate"""
    rho = 2 * 2 ** (-2 * lam) - 1
    return -0.5 * math.log2(1 - rho * rho)


cap = [math.log2(Q / (s * math.sqrt(2 * math.pi * math.e))) for s in WIDTHS]
zero = sum(n * c for n, c in zip(SIZES, cap))
print("widths modulo q:", [round(s) for s in WIDTHS], "; bits per coordinate at deficit 0:", [down(c) for c in cap], "; mean", down(zero / N), "; bytes:", int(zero / 8))
print("1,280 coordinates, bits per coordinate at deficits 3, 10, 64:", [down(bound(WIDTHS[:1], d) / SIZES[0]) for d in (3, 10, 64)],
      "; trivial from deficit", trivial(WIDTHS[:1]))
print("2,816 coordinates, bits per coordinate at deficits 3, 10, 64:", [down(bound(WIDTHS, d) / N) for d in (3, 10, 64)],
      "; bytes:", [int(bound(WIDTHS, d) / 8) for d in (3, 10, 64)])
print("  rule of thumb, log2(1 / 10.2 lambda) / 2:", [round(0.5 * math.log2(N / (2 * math.e ** 2 * math.log(2) * d)), 2) for d in (3, 10, 64)],
      "; constant", round(2 * math.e ** 2 * math.log(2), 2))
print("  information of jointly Gaussian shares, less the bound:", [round(gauss_shares(d / N) - bound(WIDTHS, d) / N, 2) for d in (3, 10, 64)])
print("  trivial from deficit", trivial(WIDTHS), "; two local pieces of half the variance have deficit", N // 2)
print("a helper by rejection sampling, over the bound at deficit 0:", round(0.5 * math.log2(math.e), 3), "bit per coordinate; with 6 spare bits on 1,280 coordinates", round(0.5 * math.log2(math.e) + 6 / 1280, 3))

for f in (1, 8):
    total = [s * s + (2 * f + 1) / (f + 1) * e * e for s, e in zip(WIDTHS, DITHER)]
    known = sum(n * 0.5 * math.log2(t / (t - f / (f + 1) * e * e)) for n, t, e in zip(SIZES, total, DITHER))
    b = bound([math.sqrt(t) for t in total], known) / 8
    print(f"majority Moulin modulo q, Gaussian model, f = {f}: deficit {known:.1f} bits, {int(b)} B per attempt, {int(b / PASS)} B per signature")
# A block is an invertible mix of 11,264 independent integers en, times one sign for each coordinate.
WT = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
WT2 = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
var_en = sum(math.comb(7, b) * sum((u + b * v) ** 2 for u, v in zip(WT, WT2)) for b in range(8)) / 512
assert var_en * 11264 == VAR_X and sum(WT) % 2 == 0 and sum(WT2) % 2 == 0
entropy = 0.5 * math.log2(2 * math.pi * math.e * (var_en + 1 / 12)) + 1
per = (math.log2(P) - entropy) * (1 - 2 ** -22.88)
att = N * per / 8
print(f"a batch modulo P at deficit 0: integers of deviation {round(math.sqrt(var_en))}, entropy under {math.ceil(10 * entropy) / 10}, {down(per)} bits per coordinate, {int(att)} B per attempt, {int(att / PASS)} B per signature, a ninth: {int(att / PASS / 9)} B")
print("  sent over bound at 725 kB, 1.3 MB, 0.36 MB (packed):", [round(x) for x in (725e3 / (att / PASS), 1.3e6 / (att / PASS), 0.36e6 / (att / PASS / 9))])

# Check 1: the closed form against the definition, at a smaller prime with the same ratios sigma / q.
q1 = 262139
x = (np.arange(q1) + q1 // 2) % q1 - q1 // 2
gap = 0.0
for s in WIDTHS:
    s1 = s * q1 / Q
    mu = np.exp(-x * x / (2 * s1 * s1)); mu /= mu.sum()
    for a in (2, 5, 200, 20000):
        gap = max(gap, abs(exact(mu, a) - term(s1, a, q1) - (0.5 * math.log2(1 - 1 / a) if CONTROLS else 0)))

# Check 2: the inequality on random joint distributions over Z_17 and random mu, some with gaps in the support.
rng, q = np.random.default_rng(1), 17
ent = lambda p: float(-(p[p > 0] * np.log2(p[p > 0])).sum())
add = (np.arange(q)[:, None] + np.arange(q)[None, :]) % q
slack = 9.0
for _ in range(3000):
    mu = np.exp(-((np.arange(q) - 8) / rng.uniform(0.5, 5)) ** 2 + rng.uniform(0, 1) * rng.normal(size=q))
    mu[rng.random(q) < rng.uniform(0, 0.4)] = 0
    if mu.sum() == 0:
        continue
    mu /= mu.sum()
    c = rng.uniform(1, 30)
    p = mu[add] ** rng.uniform(0.5, 1.5) * np.outer(np.exp(-((np.arange(q) - 3) / c) ** 2), np.exp(-((np.arange(q) - 5) / c) ** 2))
    p *= np.exp(rng.uniform(0, 0.5) * rng.normal(size=(q, q))); p /= p.sum()
    h12, h1, h2 = ent(p.ravel()), ent(p.sum(1)), ent(p.sum(0))
    cross = float(-(p[p > 0] * np.log2(mu[add][p > 0])).sum())
    lam = 2 * cross - 2 * h12 + h1 + h2
    for a in (1.2, 2, 3, 5, 10, 20, 100):
        slack = min(slack, h1 + h2 - h12 - exact(mu, a) + (0 if CONTROLS else (a - 1) / 2 * lam))

# Check 3: the limit at deficit 0 on Z_12, where the differences of the support {1, 4, 10} generate a group of 4 points.
mu = np.zeros(12); mu[[1, 4, 10]] = (0.5, 0.3, 0.2)
limit = abs(exact(mu, 1e6) - (math.log2(12 if CONTROLS else 4) - ent(mu)))

# Check 4: exponents below 2 give no bound for these widths, also where the Gaussian of order u wraps.
low = -9.0
for s in WIDTHS:
    s1 = s * q1 / Q
    logmu = -x * x / (2 * s1 * s1) - math.log(s1 * math.sqrt(2 * math.pi))
    for a in (1.00001, 1.0001, 1.001, 1.003, 1.01, 1.03, 1.1, 1.5, 1.9) + ((3,) if CONTROLS else ()):
        k = np.exp((1 - 1 / a) * logmu)
        low = max(low, math.log2(q1) - a * math.log2(k.sum()) - math.log2(float((np.abs(np.fft.fft(k / k.sum())) ** a).sum())))

checks = [gap < 1e-6, slack >= -1e-9, limit < 1e-4, low <= 0]
print("small cases:", checks)
sys.exit(0 if (not any(checks) if CONTROLS else all(checks)) else 1)
