"""Figures of proofs/lower-bounds/plain-edges.md.

Run: python3 plain-edges.py             prints each figure and asserts it (about two minutes)
     python3 plain-edges.py --controls  changes one or two constants in each section; the lines that differ rest on them

Section 4 is a mean over t uniform modulo q and uniform challenges, taken by sampling, with its standard error.
"""
import itertools
import math
import random
import sys

import numpy as np

CONTROLS = "--controls" in sys.argv
Q, G1, G2, BETA, TAU, OMEGA, N1, N2 = 8380417, 2 ** 19, 261888, 196, 49, 55, 1280, 1536
EDGE = G1 - BETA - 1
checks = []


def show(name, value, want):
    checks.append(value == want)
    print(f"  {name}: {value}" + ("" if value == want else f"   (expected {want})"))


def decompose(r):
    r = r % Q
    r0 = r % (2 * G2)
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * G2)), np.where(top, r0 - 1, r0)


print("1. Hints and the wider verifier")
reach = 2 * G2 - 1 + (2 if CONTROLS else 0)
gap = np.arange(-reach, reach + 1)
back = True
for cell in range(16):
    r1, r0 = decompose(2 * G2 * cell + gap)
    back &= bool(np.all((r1 == cell) | (np.where(r0 > 0, r1 + 1, r1 - 1) % 16 == cell)))
show("a hint reaches w1 from each gap under 2 gamma2, in all 16 cells", back, True)
show("room beyond gamma2 for A y - 2 gamma2 w1", 2 * G2 - 1 - G2 - TAU * (4096 + 4), 60987)
show("largest W that keeps the bound 724,481", 724481 - EDGE, 200390)
show("bound on the first part of the MSIS solution, less W", 2 * EDGE, 1048182)

print("2. A uniform matrix")
for bits, want in ((20, "-55.3"), (16, "-54.6")):
    eta = 256 * (9.0 ** -20 + 2.0 ** (-4 * bits))
    show(f"log2 eta at masses up to 2^-{bits}, rounded up", f"{math.ceil(10 * math.log2(eta)) / 10:.1f}", want)
root = next(x for x in (pow(g, (Q - 1) // 8, Q) for g in range(2, 50)) if pow(x, 4, Q) == Q - 1)
span = 8 if not CONTROLS else 60
d = np.arange(-span, span + 1)
left = (d[:, None] + d[None, :] * root) % Q
right = (-(d[:, None] * pow(root, 2, Q) + d[None, :] * pow(root, 3, Q))) % Q
show("relations with coefficients up to 8 among 1, w, w^2, w^3 for a root w of X^4 + 1, zero included",
     int(np.isin(left.ravel(), right.ravel()).sum()), 1)
ETA = 2.0 ** -54.6
loop = 13107
show("log2 of the distance of a stock answer from the box at L = 13,107, rounded up",
     math.ceil(math.log2(4 * (loop * 2.0 ** -55.3 + loop ** 2 * 2.0 ** -397))), -39)
show("576 over 1,048,182, %", f"{100 * 576 / (2 * EDGE):.3f}", "0.055")

print("3. Real masks, j = 0")
size = 2 * EDGE + 1
pi0, a, w, p = 1 - (1 - 2 / size) ** N1, 8 / Q, (9 if not CONTROLS else 7), 0.13
far = pi0 - N1 * 2 * a / w / p
show("log2 of the least distance, rounded down", f"{math.floor(10 * math.log2(far)) / 10:.1f}" if far > 0 else "none", "-11.5")
show("log2 of the factors on eps_out and on delta, rounded up",
     f"{math.ceil(10 * math.log2(N1 / p)) / 10:.1f}, {math.ceil(10 * math.log2(2 * N1 / p)) / 10:.1f}", "13.3, 14.3")
out = (p * (pi0 - 2.0 ** -20) - N1 * 2 * a / 9) / N1
show("log2 of the least eps_out + 2 delta at distance 2^-20, rounded down", f"{math.floor(10 * math.log2(out)) / 10:.1f}", "-24.8")
gyre = max(1 - (1 - 2 * (j + 1) / size) ** N1 - N1 * (j + 1) * (j + 2) * a / 576 / 0.185 for j in range(576))
show("least distance at W = 576 and p = 0.185", f"{gyre:.2f}", "0.10")

print("4. Tests on single places")


def tail(p, k):
    """The chance of k or more ones, for each prefix of the columns."""
    dist = np.zeros((len(p), k + 1))
    dist[:, 0] = 1
    tails = np.zeros((len(p), p.shape[1] + 1))
    for j in range(p.shape[1]):
        moved = dist[:, :-1] * p[:, j:j + 1]
        dist[:, :-1] -= moved
        dist[:, 1:] += moved
        tails[:, j + 1] = dist[:, -1]
    return tails


def packed(p, m):
    """The largest chances of p, kept in turn up to the sum m."""
    s = np.sort(p)[::-1]
    return np.clip(m - (np.cumsum(s) - s), 0, s)


rnd, broken, cases = random.Random(1), 0, 0
while cases < 20000:
    n = rnd.randint(3, 9)
    k = rnd.randint(2, n)
    p = np.array([rnd.random() ** 2 * 0.9 for _ in range(n)])
    q = p * np.array([rnd.choice((0, 1, rnd.random())) for _ in range(n)])
    star = packed(p, q.sum())
    if (np.sum(star / (1 - star)) <= k - 1) != CONTROLS:
        cases += 1
        t = tail(np.array([q, star]), k)[:, -1]
        broken += t[0] < t[1] - 1e-12
show("small cases, of 20,000, in which the packed chances do not give the least tail", broken, 0)

rng = np.random.default_rng(4)
i, j = np.arange(256)[:, None], np.arange(256)[None, :]


def chances(challenges):
    t0 = (rng.integers(0, Q, size=(6, 256)) + 4095) % 8192 - 4095
    shifts = np.concatenate([np.where(j >= i, 1.0, -1.0) * t[(j - i) % 256] for t in t0], axis=1)
    places = np.argsort(rng.random((challenges, 256)), axis=1)[:, :TAU]
    c = np.zeros((challenges, 256))
    np.put_along_axis(c, places, rng.integers(0, 2, size=places.shape) * 2.0 - 1, axis=1)
    return np.maximum(np.abs(c @ shifts) - 197, 0) / 523777


keys, each = 500, 6
p = -np.sort(-np.concatenate([chances(each) for _ in range(keys)]), axis=1)
limit = OMEGA + (20 if CONTROLS else 0)
tails = tail(p, limit + 1)
left = np.concatenate([np.zeros((len(p), 1)), np.cumsum(p, axis=1)], axis=1) - p.sum(axis=1)[:, None]
slope = np.divide(np.diff(tails, axis=1), p, out=np.zeros_like(p), where=p > 0)
show("mean of the sum of chances", f"{p.sum(axis=1).mean():.1f}", "38.2")
show("all 3,000 pairs have odds that sum to at most 55", bool(np.all((p / (1 - p)).sum(axis=1) <= OMEGA)), True)


def g(lam, eps):
    """For each pair, the largest value of exp(m' - m) (1 + lam eps - lam tau(m'))."""
    room = 1 + lam * eps - lam * tails[:, :-1]
    step = np.clip(np.divide(room, lam * slope, out=np.full_like(p, np.inf), where=slope > 0) - 1, 0, p)
    return np.max(np.exp(left[:, :-1] + step) * (room - lam * slope * step), axis=1)


for bits, want in ((24.8, "18.0"), (64, "34.9"), (128, "44.6")):
    eps, lo, hi = 2.0 ** -bits, bits - 12.0, bits + 12.0
    for _ in range(18):
        x, y = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
        lo, hi = (lo, y) if g(2.0 ** x, eps).mean() < g(2.0 ** y, eps).mean() else (x, hi)
    per_key = g(2.0 ** lo, eps).reshape(keys, each).mean(axis=1)
    mean, err = per_key.mean(), per_key.std(ddof=1) / math.sqrt(keys)
    bound = mean + 3 * err + (1 + 2.0 ** lo * eps) * ETA / 0.195
    print(f"    at eps = 2^-{bits}: lambda eps = 2^{lo - bits:.1f}, mean 2^{math.log2(mean):.2f}, standard error {100 * err / mean:.1f}%")
    show(f"log2 of the cut at eps = 2^-{bits}, with three standard errors and eta, rounded down",
         f"{math.floor(-10 * math.log2(bound)) / 10:.1f}", want)
    if bits < 30:
        wide = mean + 3 * err + (1 + 2.0 ** lo * eps) * 256 * (9.0 ** -20 + 2.0 ** -36) / 0.195
        show("the same at masses up to 2^-9", f"{math.floor(-10 * math.log2(wide)) / 10:.1f}", want)
none = np.exp(np.log1p(-p[:, limit:]).sum(axis=1)).reshape(keys, each).mean(axis=1)
bound = none.mean() + 3 * none.std(ddof=1) / math.sqrt(keys) + ETA / 0.195
show("log2 of the cut at eps = 0", f"{math.floor(-10 * math.log2(bound)) / 10:.1f}", "49.0")
show("share with more than 55 marks under no test on hints, %", f"{100 * tails[:, -1].mean():.2f}", "0.37")

print("5. Skip")


def second(cols, rows, b1, b2):
    """The least k, and log2 of the chance of another preimage up to b1 and b2, for key polynomials of length 64,000."""
    least = 256 - int(256 * math.log(64000 + 16 * b1) / math.log(Q))
    base = cols * math.log2(2 * b1 + 1) + rows * math.log2((2 * b2 + 1) / Q)
    terms = [math.log2(math.comb(256, k)) + k * base for k in range(least, 257)]
    return least, math.ceil(max(terms) + math.log2(sum(2.0 ** (x - max(terms)) for x in terms)))


def ball(n, beta):
    y2, radius = (np.arange(-G1 + 1, G1 + 1) / G1) ** 2, (245000 + beta + (60000 if CONTROLS else 0)) / G1
    return min(n * (math.log(float(np.exp(-th * y2).mean())) + th * radius ** 2) for th in np.arange(0.02, 4, 0.02)) / math.log(2)


def chi(n, room, sigma):
    r = (room / sigma) ** 2
    return -n / 2 * (r - 1 - math.log(r)) / math.log(2)


def inside(s1, s2, b1, b2, n1=N1, n2=N2):
    """The share of Gaussian keys of widths s1 and s2 with coefficients up to b1 and b2."""
    return math.erf((b1 + 0.5) / s1 / math.sqrt(2)) ** n1 * math.erf((b2 + 0.5) / s2 / math.sqrt(2)) ** n2


show("least k, and log2 of the chance of another preimage, rounded up, up to 4,000 and 1,248",
     second(5, 6, 4000, 1248 if not CONTROLS else 2500), (68, -160))
show("log2 of the chance that a stock key has no coefficient of size 4", f"{2816 * math.log2(7 / 9):.0f}", "-1021")
show("log2 of the mass of the ball for one stock nonce, rounded up", math.ceil(ball(N1, BETA)), -152)
show("log2 of the chance of a long nonce at width 124,000, rounded up", math.ceil(chi(N1, 245000 - 98000, 124000)), -60)
show("log2 of the chance that a try fails, ML-DSA-65 at 1,600 and ML-DSA-87 at 1,248, rounded up",
     [math.ceil(math.log2(2 * n) - G2 ** 2 / (2 * t * (4096 + b) ** 2) / math.log(2)) for n, t, b in ((N2, 49, 1600), (2048, 60, 1248))],
     [-19, -16])
show("least k and another preimage, up to 3,600 and 1,600", second(5, 6, 3600, 1600), (68, -65))
show("ML-DSA-87: least k and another preimage up to 2,000 and 1,248, ball, long nonce at width 100,000",
     (second(7, 8, 2000, 1248), math.ceil(ball(1792, 120)), math.ceil(chi(1792, 245000 - 125000, 100000))), ((72, -500), -213, -97))
show("log2 of the chance that width 1,024 passes the length 43,800, rounded up", math.ceil(chi(N1, 43800 / math.sqrt(N1), 1024)), -66)
show("49 times 43,800, plus 5 sqrt(1280), is at most 98,000 sqrt(1280)", 49 * 43800 + 5 * math.sqrt(N1) <= 98000 * math.sqrt(N1), True)
show("share of keys of widths 1,024 and 334 outside 4,000 and 1,248", f"{1 - inside(1024, 334, 4000, 1248):.2f}", "0.33")
show("ML-DSA-87: share of keys of widths 458 and 205 inside 2,000 and 1,248, rounded down",
     math.floor(100 * inside(458, 205, 2000, 1248, 1792, 2048)) / 100, 0.97)

print("6. Locks")
fail = 1 - (1 - (3136 if not CONTROLS else 3000) / Q) ** N1
show("length over q", f"{math.floor(100 * (1 - 1 / Q) * 9 * (Q * (fail - 1e-4) - math.sqrt(Q / 2)) / Q) / 100:.2f}", "3.42")
gj = (1 - fail) * (1 - 6561 / Q) ** 273
rest = (1 - 6561 / Q) ** (N2 - 273)
show("g_J and g_R", f"{gj:.4f}, {rest:.4f}", "0.5001, 0.3719")
hide = 1 - gj - 2.0 ** -31
small = all(9 * (Q * s - 1 / (4 * (hide - s))) >= 24.17 * rest * s * Q - 9 for s in np.linspace(0, 0.25, 2001))
large = all(9 * (Q * min(s, hide) - math.sqrt(Q / 2)) >= 24.17 * rest * s * Q - 9 for s in (0.25, min(hide, gj), gj))
show("both forms give 24.17 g_R s q - 9, on a grid below 1/4 and at the corners above", small and large, True)
show("lengths over q for a signature at 2^-15, rounded down",
     f"{math.floor(10 * ((1 - 1 / Q) * (24.17 * Q * (2.0 ** -15 - 2.0 ** -29) - 9) - 5 * Q * 2.0 ** -64) * 2 ** 15 / Q) / 10:.1f}", "24.1")
show("rows and opened values over q at 2^-20, rounded down", f"{math.floor(10 * 24.17 * (1 - 2.0 ** -9)) / 10:.1f}", "24.1")
show("values over q that 2^20 attempts open", round(2 ** 20 * 2816 / Q), 352)
sys.exit(0 if (not all(checks) if CONTROLS else all(checks)) else 1)
