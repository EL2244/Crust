"""Numbers for proofs/lower-bounds/reject-sets.md: local tests under a count of attempts and on any signer set.

Run:  python3 reject-sets.py              prints the tables and checks them against the text
      python3 reject-sets.py --controls   takes shifts that are a fifth shorter; each check of a table must then fail

Table 1 solves n = bound at the error D n / A, for A = 2^44 and 2^60 attempts, for the bounds of reject-gauss.md and reject-talk.md and for Theorem 13 of
reject-gap.md. Table 2 evaluates Theorem 2 at 17 of 25. Uniform challenges are split into a typical set, on which the mean
of exp(-B sqrt(Y)) is taken over sampled challenges, and a rest of chance at most 1/500, read at the worst spectrum.
Tables in B and in the block weight are convex, so linear interpolation lies above them. Hard pairs are covered by cells,
each read at its lower corner for the shift. At free widths the count is the larger of the bound and the refusals,
by Lemmas 2 and 3 of reject-counts.md.
"""
import math
import sys

import numpy as np
from scipy.integrate import quad
from scipy.special import log_ndtr, ndtri

from _refusals import tangent

CONTROLS = "--controls" in sys.argv
T, N, TAU, F, LONGEST, ZETA, OUT = 17, 256, 49, 2.21, 2.0 ** 10, 2.0 ** -34, 1 / 500
SHRINK = 0.8 if CONTROLS else 1
seen = []


def check(name, values, printed, room=1.07):
    holds = all(1.005 * p <= v < room * p for v, p in zip(values, printed))
    seen.append(holds)
    print(("ok   " if holds else "FAIL ") + name + ": " + ", ".join(f"{v:.4g}" for v in values))


HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]  # deviations on s2 and on s1
LINE = np.array([[a ** (1 - u / 100) * b ** (u / 100) for a, b in zip(p, r)] for p, r in zip(HARD, HARD[1:]) for u in range(100)] + [HARD[-1]])
ends = lambda p, r, u: [a ** (1 - u) * b ** u for a, b in zip(p, r)]
fine = lambda steps: np.array([ends(HARD[0], HARD[1], u / steps) for u in range(-6 * steps, 0)] + [ends(p, r, u / steps) for p, r in zip(HARD, HARD[1:]) for u in range(steps)]
                              + [ends(HARD[-2], HARD[-1], u / steps) for u in range(steps, 5 * steps)])
corners = lambda c: (np.column_stack([c[:-1, 0], c[1:, 1]]), np.column_stack([c[1:, 0], c[:-1, 1]]))
WIDE = fine(100)
CELLS = np.vstack([[0, WIDE[0, 1]], corners(WIDE)[0], [WIDE[-1, 0], 0]])  # lower corners, with the line extended at both ends
refused_z = lambda w: (1 - math.erfc(524092 / w / math.sqrt(2))) ** -1280


LINES = [tangent(m, c) for m, c in ((70, 26500), (71, 27000), (72, 27500), (73, 28000), (74, 28500), (75, 29000), (76, 29500), (77, 30000), (78, 30500),
                                    (80, 31000), (82, 31500), (83, 32000), (84, 32500), (85, 33000), (86, 33500), (87, 34000), (88, 34500),
                                    (89, 35000), (90, 35500), (91, 36000), (92, 36500), (93, 37000), (94, 37500), (96, 38000))]
refused_hints = lambda second: math.exp(max(c + s * math.log(second) for c, s in LINES))  # one width under 220,000 on the block


FIRST = [((w, 24500), refused_z(w)) for w in range(124000, 230000, 200)]
HINTED = {s: refused_hints(s) for s in range(24000, 41000, 50)}
BOTH = [((w, s), refused_z(w) * h) for w in range(130000, 200000, 250) for s, h in HINTED.items()]


def squares(pairs, widths):
    return SHRINK ** 2 * TAU * 1280 * pairs[:, 1] ** 2 / widths[0] ** 2, SHRINK ** 2 * TAU * 1536 * pairs[:, 0] ** 2 / widths[1] ** 2


def at_line(count, spent, attempts=2.0 ** 44):
    """The n with n = count(error), at the error spent * n / attempts and Q = attempts / n."""
    low, high = 0.0, 20.0
    for _ in range(22):
        mid = (low + high) / 2
        low, high = (mid, high) if count(attempts / math.exp(mid), spent) > math.exp(mid) else (low, mid)
    return math.exp(low)


def front_of(choices):
    front = []
    for shift, refused, widths in sorted((sum(squares(LINE, w)).min(), r, w) for w, r in choices):
        if not front or refused < front[-1][0]:
            front.append((refused, widths))
    return front


FIRST, BOTH = front_of(FIRST), front_of(BOTH)


def least(count, front):
    """The least over widths of the larger of the count and the refusals, along the front of shortest shifts."""
    low, high = 0, len(front) - 1
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (mid, high) if count(front[mid][1]) < front[mid][0] else (low, mid)
    return min(max(count(w), r) for r, w in front[max(low - 3, 0):high + 4])


# Table 1: a fixed set.
density = lambda x: math.exp(-x * x / 2) / math.sqrt(2 * math.pi)


def psi_norm(k):
    lg = lambda y: -y * y / 2 - math.log(2 * math.pi) / 2
    below = quad(lambda y: math.exp(2 * log_ndtr(y) - lg(y)), -12, k, points=[0, k / 2, k - 0.3], epsrel=1e-10)[0]
    upper = math.exp(log_ndtr(-k))
    rest = quad(lambda y: math.exp(2 * log_ndtr(-y) - lg(y)), k, k + 12, epsrel=1e-10)[0]
    return math.sqrt(below + upper / density(k) ** 2 - 2 * (density(k) - k * upper) / density(k) + rest)


KS = np.arange(1, 9.5, 0.02)
ROOT_V = np.sqrt((KS + 1 / KS) / np.array([density(k) for k in KS]))
PSI = np.array([psi_norm(k) for k in KS])


def fixed(widths, q, spent, priced=0, honest=False, t=T):
    one, two = squares(LINE, widths)
    i = np.argmin(one + two)
    w1, w2 = one[i] / (one[i] + two[i]), two[i] / (one[i] + two[i])
    b = math.sqrt((1 - 98 * w1 / 1280) ** w1 * (1 - 98 * w2 / 1536) ** w2 * (one[i] + two[i]) * t)
    x = math.sqrt(spent / q) * (1 + ROOT_V) + math.sqrt(priced / (4 * q)) * (1 + PSI)
    ok = x < (1 / t if honest else 1)
    kappa, x = np.minimum(2, (KS + KS / (KS * KS + 2)) * b)[ok], x[ok]
    return math.exp(max(0, np.max(t * kappa + (t * np.log(1 - x) + np.log(1 - t * x) if honest else 2 * t * np.log(1 - x)))))


print("Table 1: 17 of 17; reference widths, best first width, both widths free")
for name, spent, priced, honest, printed in (("free inputs, D = 1", 1, 0, False, {44: (880, 380, 340), 60: (6900, 2100, 1490)}),
                                            ("honest play, D = 1", 1, 0, True, {44: (850, 370, 340), 60: (6800, 2100, 1480)}),
                                            ("free inputs, D = 133", 133, 0, False, {44: (300, 150, 150), 60: (2900, 1050, 810)}),
                                            ("hints and D = 133", 133, 2816, False, {44: (230, 120, 125), 60: (2400, 920, 730)})):
    for bits in printed:
        count = lambda w: at_line(lambda q, d: fixed(w, q, d, priced, honest), spent, 2.0 ** bits)
        check(f"{name}, 2^{bits} attempts", [count((124000, 24500)), least(count, FIRST), least(count, BOTH)], printed[bits])

# Table 2: any 17 of 25. Spectra of challenges, in units of their mean.
rng = np.random.default_rng(1)


def spectra(count):
    c = np.zeros((count, N))
    for row in c:
        row[rng.choice(N, TAU, replace=False)] = rng.choice([-1.0, 1.0], TAU)
    return np.abs(np.fft.fft(c * np.exp(1j * np.pi * np.arange(N) / N), axis=1)) ** 2 / TAU


def tail(spec, theta):
    """Chernoff's bound on ln Pr[Y > theta] for five polynomials of weight 1/5, the worst split of the weights."""
    top = spec.max(axis=1, keepdims=True)
    return np.min([-t[:, 0] * theta - 2.5 * np.log1p(-2 * t * spec / (5 * N)).sum(axis=1) for t in (u * 5 * N / (2 * top) for u in np.arange(0.05, 1, 0.05))], axis=0)


THETA, PEAK = 1.75, 14
typical = lambda spec: (spec.max(axis=1) <= PEAK) & (tail(spec, THETA) <= math.log(ZETA / T))
outside = sum((~typical(spectra(10000))).sum() for _ in range(10)) / 1e5
print(f"share of 100,000 sampled challenges outside the typical set: {outside:.5f}")
assert outside < OUT / 2
sample = spectra(400)
sample = sample[typical(sample)]
shape = N / (2 * TAU)
worst_tail = lambda theta: -5 * shape * (theta - 1 - math.log(theta))
THETA_W = next(th for th in np.arange(1, 20, 0.01) if worst_tail(th) <= math.log(ZETA / T))
BS, WS, SS = np.arange(0, 60.01, 0.25), np.arange(0, 1.001, 0.05), np.concatenate([[0], np.exp(np.arange(-9, 6.3, 0.01))])


def table(log_l):
    """ln E exp(-B sqrt(Y)) on the grid, from exp(-B sqrt(y)) as a mixture of exp(-t y); log_l(s) is for one polynomial."""
    out = np.zeros((len(BS), len(WS)))
    v = np.arange(-7, 5, 0.04)
    for i, b in enumerate(BS[1:], 1):
        t = b / 2 * np.exp(v)
        weight = b / (2 * math.sqrt(math.pi)) * t ** -0.5 * np.exp(-b * b / (4 * t)) * 0.04
        for j, w in enumerate(WS):
            out[i, j] = math.log(np.mean(np.exp(5 * log_l(t * w / 5) + 6 * log_l(t * (1 - w) / 6)) @ weight))
    return out


grid = np.array([-0.5 * np.log1p(2 * s * sample / N).sum(axis=1) for s in SS]).T
TYPICAL = table(lambda s: np.array([np.interp(s, SS, g) for g in grid[:100]]))
WORST = table(lambda s: -shape * np.log1p(s / shape)[None, :])


def read(tab, b, w):
    b = np.minimum(b, BS[-1] - 1e-9)
    i, j = (b / 0.25).astype(int), np.minimum((w / 0.05).astype(int), len(WS) - 2)
    u, v = b / 0.25 - i, w / 0.05 - j
    return (1 - u) * ((1 - v) * tab[i, j] + v * tab[i, j + 1]) + u * ((1 - v) * tab[i + 1, j] + v * tab[i + 1, j + 1])


def slope(x, error, t, theta, peak):
    """lambda(K) at the largest K that the error allows for a rest of squared length t; 0 if there is none. At the worst
    spectrum theta t stands for 1 + theta (t - 1), which keeps the function of Theorem 2 (ii) concave."""
    s = peak / (5 * N)
    root = x / np.sqrt(error * (1 + s) / (1 - s) ** 2 * (theta * t if peak == TAU else 1 + theta * (t - 1))) - 1
    k = -ndtri(1 / np.maximum(root, 1 + 1e-9) ** 2)
    return np.where(root > 1 + 1e-9, np.exp(-k * k / 2 - log_ndtr(-k)) / math.sqrt(2 * math.pi), 0)


XS = np.exp(np.arange(math.log(0.004), math.log(0.055), 0.08))
LONG = T * F - T + 1


def factor(x, error, theta, peak, equal, low=F, high=F):
    one = lambda t, u: (slope(x, error, u, theta, peak) ** 2 * t) ** (1 / 3)
    return (T * one(low, high)) ** 1.5 if equal else ((T - 1) * one(1.0, 1.0) + one(LONG, LONG)) ** 1.5


def shapes_hold(error, x):
    """(lambda^2 t)^(1/3) rises on [1, 2^10] and is concave on [1, T F - T + 1]."""
    good = True
    for theta, peak in ((THETA, PEAK), (THETA_W, TAU)):
        f = lambda t: (slope(x, error, t, theta, peak) ** 2 * t) ** (1 / 3)
        good &= bool(np.all(np.diff(f(np.exp(np.linspace(0, math.log(LONGEST), 400)))) > 0) and np.all(np.diff(f(np.linspace(1, LONG, 400)), 2) < 0))
    return good


def anyset(widths, error, equal=True, uniform=True, pairs=CELLS, low=F, high=F, xs=XS):
    """The least attempts over the cells; error is a number, or one number for each cell."""
    one, two = squares(pairs, widths)
    b0, w = np.sqrt(one + two), one / (one + two)
    best = np.ones(len(pairs))
    for x in xs:
        u = np.exp(read(WORST, b0 * factor(x, error, THETA_W, TAU, equal, low, high), w))
        if uniform:
            u = np.exp(read(TYPICAL, b0 * factor(x, error, THETA, PEAK, equal, low, high), w)) + OUT * u
        best = np.maximum(best, (1 - T * x) / (u / (1 - x) ** T + ZETA))
    return best.min()


# Gaussian keys with hints. A key is s >= 1 times a point of the line. Cells read the shift at the lower corner, and the
# budget at the upper one, over all hard pairs under it and at most eight times narrower.
CURVE = fine(200)
LOW, HIGH = corners(CURVE[np.abs(np.log(CURVE[:, 0] / 1.5)) < 0.75])
SCALES = np.concatenate([1 + np.arange(0, 0.06, 0.002), 1.06 * 1.02 ** np.arange(0, 34)])
keys, budget = [], []
for s0, s1 in zip(SCALES, SCALES[1:]):
    up = HIGH * s1
    r2, r1 = up[:, None, 0] / corners(WIDE)[0][None, :, 0], up[:, None, 1] / corners(WIDE)[0][None, :, 1]
    keys.append(LOW * s0)
    budget.append(np.where((r2 >= 1) & (r1 >= 1), 1536 * (np.minimum(r2, 8) ** 2 - 1) + 1280 * (np.minimum(r1, 8) ** 2 - 1), 0).max(axis=1))
keys, budget = np.vstack(keys), np.concatenate(budget)
REST = np.vstack([LOW * SCALES[-1], CELLS[np.abs(np.log(np.maximum(CELLS[:, 0], 1e-9) / 1.5)) > 0.73]])


def hinted(widths, q, spent, low=F, high=F):
    error = lambda b: (math.sqrt(spent / q) + np.sqrt(b / (4 * q))) ** 2
    shift = sum(squares(keys, widths))
    near = shift < 1.25 * shift.min()
    return min(anyset(widths, error(budget[near]), pairs=keys[near], low=low, high=high),
               anyset(widths, error(budget[~near]), pairs=keys[~near], low=low, high=high, xs=XS[8::4]))


def outer(widths, q, spent, low, high):
    """Keys outside the cells. Beyond twice the line the budget is at most 63 * 2,816. Far along the line a key of scale s has
    the budget of that scale, which the slopes of the line bound by 2,816 (s^6 - 1)."""
    error = lambda b: (math.sqrt(spent / q) + math.sqrt(min(b, 2816 * 63) / (4 * q))) ** 2
    side = REST[len(LOW):]
    return min([anyset(widths, error(2816 * 63), pairs=REST[:len(LOW)], low=low, high=high)]
               + [anyset(widths, error(2816 * ((1.02 * s1) ** 6 - 1)), pairs=side * s0, low=low, high=high) for s0, s1 in ((1, 1.1), (1.1, 1.3), (1.3, 1.6), (1.6, 2), (2, 99))])


print(f"theta at the worst spectrum: {THETA_W:.2f}")
print("Table 2: some set of 17 of 25; reference widths, best first width, both widths free")
columns = lambda count: [count((124000, 24500)), least(count, FIRST), least(count, BOTH)]
for name, equal, uniform, printed, printed44 in (("equal rests, uniform challenges", True, True, (13.9e6, 770000, 135000), (8500, 2900, 1900)), ("equal rests, any challenges", True, False, (3.1e6, 270000, 66000), (4400, 1600, 1200)),
                                                 ("any rests and shares, uniform challenges", False, True, (390000, 46000, 16000), (1900, 790, 640))):
    check(name + ", error 2^-64", columns(lambda w: anyset(w, 2.0 ** -64, equal, uniform)), printed)
    check(name + ", 2^44 attempts, D = 1", columns(lambda w: at_line(lambda q, d: anyset(w, d / q, equal, uniform), 1)), printed44)
check("equal rests, uniform challenges, 2^44 attempts, D = 1.5, both widths free", [least(lambda w: at_line(lambda q, d: anyset(w, d / q), 1.5), BOTH)], (1800,))
check("equal rests, uniform challenges, 2^44 attempts, D = 133", columns(lambda w: at_line(lambda q, d: anyset(w, d / q), 133)), (1800, 780, 650))
check("the same with hints", columns(lambda w: at_line(lambda q, d: hinted(w, q, d), 133)), (1480, 660, 560))
check("the same with hints at Q = 2^64", columns(lambda w: hinted(w, 2.0 ** 64, 133)), (3.4e6, 250000, 58000))
if CONTROLS:
    print(f"\n{sum(seen)} of {len(seen)} checks hold")
    sys.exit(1 if sum(seen) else 0)
TS = F * 1.004 ** np.arange(0, 12)
TS = np.concatenate([TS, TS[-1] * 1.15 ** np.arange(1, 45)])
longer = outside_cells = shapes = True
for w in ((124000, 24500), (190000, 24500), (156000, 31000)):
    for error in (2.0 ** -64, 2.0 ** -33, 2.0 ** -31, 2.0 ** -26):
        longer &= min(anyset(w, error, low=lo, high=hi) for lo, hi in zip(TS, TS[1:])) > 0.995 * anyset(w, error)
    for q in (2.0 ** 64, 2.0 ** 35, 2.0 ** 33):
        short = [F, 1.006 * F, 1.016 * F, 1.03 * F, 1.06 * F, 1.15 * F, 3, 4.5, 8, 16]
        longer &= min(hinted(w, q, 133, lo, hi) for lo, hi in zip(short, short[1:])) > 0.99 * hinted(w, q, 133)
        outside_cells &= min(outer(w, q, 133, lo, hi) for lo, hi in zip(short, short[1:])) > hinted(w, q, 133)
    for error in (2.0 ** -64, 2.0 ** -35, 2.0 ** -33):
        x = max(XS, key=lambda x: anyset(w, error, False, xs=[x]))
        shapes &= shapes_hold(error, x) and anyset(w, error, False, xs=[x]) > 0.99 * anyset(w, error, False)
for name, held in (("longer rests, up to 2^10 (16 with hints), give no lower count", longer), ("keys outside the cells give no lower count", outside_cells),
                   ("the function of Theorem 2 (ii) rises and is concave at the best x", shapes)):
    print(("ok   " if held else "FAIL ") + name)
    seen.append(held)
print(f"\n{sum(seen)} of {len(seen)} checks hold")
sys.exit(0 if all(seen) else 1)
