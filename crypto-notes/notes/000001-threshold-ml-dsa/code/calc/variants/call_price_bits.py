"""Numbers on the bits of the call of a joint test: pins before the challenge, one round after it, and a hidden coin.

Run:  python3 call_price_bits.py              prints the figures and checks each against the text
      python3 call_price_bits.py --controls   changes a premise of most figures, and else the figure or its target; each check must then fail
"""
import sys
from math import comb, exp, expm1, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar
from scipy.special import log_ndtr, ndtr

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.06 * printed, f"{x:.4g}")


def about(name, x, printed, tol=.02):
    check(name, abs(x / printed - 1) < tol, f"{x:.4g}")


T, B0, DIM, PIECE = 17, .02028, 256, 750
EPS = 2.0 ** (-44 if CONTROLS else -64)
M = 12 if CONTROLS else T - 1                   # partners in the counts of bits
W = [11 / 140] * 5 + [17 / 168] * 6
Y = np.linspace(-9, 15, 241)
DY = Y[1] - Y[0]


def r_any(rho, m):                              # bits per pinned dimension, any pins
    t = max(0.0, rho * (m * rho - 1) / (m - 1))
    return -.5 * (log(1 + (m - 1) * t) + (m - 1) * log(1 - t)) / log(2)


def r_gauss(rho, m):                            # the same for Gaussian pins
    return 0.0 if rho <= 1 / m else -.5 * (log(m * rho) + (m - 1) * log((1 - rho) * m / (m - 1))) / log(2)


def share(bits, m, r):
    if m == 1 or r(1 - 1e-12, m) <= bits:
        return 1.0
    return 1 / m if bits <= 0 else brentq(lambda x: r(x, m) - bits, 1 / m, 1 - 1e-12)


def half(b, rhos, k):
    """The chain with the weight on a half-space of the summed scores, for shifts of one length b."""
    a, ld = k * sqrt(T), log_ndtr(-k)
    ref, real = (np.exp(-(Y + x) ** 2 / 2) / sqrt(2 * pi) * DY for x in (0, b))
    err = 0
    for n in range(T):
        rem, rho = T - n - 1, rhos[n]
        s = np.linspace(-12, a + 25, 401) if n else np.zeros(1)
        if rem == 0:
            p0, p1 = ndtr(s - a), ndtr(s - a - b)
            h = exp(-ld) * np.array([np.sqrt(p0 * (1 - p0)), np.sqrt(p1 * (1 - p0) ** 2 + (1 - p1) * p0 ** 2)])
        else:
            d = np.exp(log_ndtr((s[:, None] + Y - a) / sqrt(rem)) - ld) - np.exp(log_ndtr((s - a) / sqrt(rem + 1)) - ld)[:, None]
            h = np.sqrt(np.array([d * d @ ref, d * d @ real]))
        if n == 0:
            err += h.sum()
            continue
        m, ds = s + n * b, s[1] - s[0]
        e = np.sqrt(h * h @ (np.exp(-m * m / (2 * n)) / sqrt(2 * pi * n) * ds)).sum()          # honest play
        if rho < 1 - 1e-6:                                                                   # plays
            e = min(e, (np.exp(-m * m / (2 * n * (1 + rho))) / sqrt(2 * pi * n * sqrt(1 - rho * rho)) * h.sum(0)).sum() * ds)
        err += e
    return exp(log_ndtr(-k - b * sqrt(T)) - ld) + err * sqrt(EPS)


def attempts(b, rhos):
    return exp(-minimize_scalar(lambda k: log(half(b, rhos, k)), bounds=(4, 24), method="bounded", options={"xatol": .02}).fun)


def pinned(b, size, r):
    return attempts(b, [1] + [share(8 * size / DIM, m, r) for m in range(1, T)])


def cut(b):                                     # the joint cut on a shift of length b
    def err(lg):
        k = (b * b / 2 - lg) / b
        return exp(lg + log_ndtr(b - k)) - 2 * exp(lg / 2 - b * b / 8 + log_ndtr(b / 2 - k)) + exp(log_ndtr(-k)) - EPS * exp(lg)
    return exp(-brentq(err, -9.6 * b - b * b, -3 * b))


def kappa(k, b0):
    y = np.linspace(k, k + 12, 12001)
    w = np.exp(-(y * y - k * k) / 2)
    w /= w.sum()
    return brentq(lambda x: x - float(w @ y ** -x) ** (-1 / x) * T * b0 * sqrt(np.prod([(1 - 2 * max(1, x / 2) * 49 * v / (256 * T)) ** v for v in W])), .01, 30)


def eta(b, many):
    return min((10 * (2 * s - 1) * many ** (1 / s) * sqrt(EPS) / b) ** (2 * s / (s + 1)) for s in range(2, 200))


def one_round(b0, many):                        # the better of the two forms of Theorem 3
    best = 0
    for k in np.arange(2, 8.2, .05):
        d, x, e = ndtr(-k), sqrt(T * EPS) * (1 + ndtr(-k) ** -.5), eta(b0 * sqrt(T), many)
        n = d ** (-1 / T) * exp(-kappa(k, b0) * (T - 1) / T)
        if x < 1:
            best = max(best, (1 - x) ** 2 / (n + T * e / d), ((1 - x) ** 2 + n) / (exp(-kappa(k, b0)) + n * (1 + T * e) + T * e / d))
    return best


print("Controls that main prints")
at_least("checked inputs at T = 17: 15.1", max((1 - min(1, sqrt(T * EPS) * (1 + ndtr(-k) ** -.5))) ** 2 * exp(kappa(k, B0)) for k in np.arange(5, 8.4, .05)), 15.1)
about("the cut at joint shifts 0.345: 18", cut(.345), 18, .03)
about("the cut at joint shifts 0.513: 83", cut(.513), 83, .03)

b = B0 * sqrt(T)
print("Pins before the challenge, 17 signers, reference widths")
about("all pinned: 15.4", attempts(b, [1] * T), 15.4)
ks = minimize(lambda k: log(exp(np.sum(log_ndtr(-k - b) - log_ndtr(-k))) + sqrt(EPS) * np.sum(
    np.exp(np.concatenate([[0], np.cumsum(log_ndtr(-k - b) - log_ndtr(-k))[:-1]]))
    * (np.sqrt(1 / ndtr(-k) - 1) + np.sqrt(ndtr(-k - b) * (1 / ndtr(-k) - 1) ** 2 + ndtr(k + b))))), np.linspace(5, 7, T), method="BFGS")
at_least("key parts pinned, pieces free: 11,000", exp(-ks.fun), 11000)
for size, rho, a, enough in ((0, .07, 210, None), (100, .38, 33, 129), (200, .55, 23.8, 55), (300, .67, 20.2, 37), (400, .76, 18.4, 29), (600, .87, 16.6, 23), (1000, .96, 15.4, 20)):
    x = share(8 * size / DIM, M, r_gauss)
    check(f"{size} B: share at most {rho}", x <= rho < x + .011, f"{x:.3f}")
    at_least(f"{size} B: attempts {a}", pinned(b, size, r_gauss), a)
    if enough:
        about(f"{size} B: the cut on the pinned part {enough}", cut(b * sqrt(T / x)), enough, .03)
for size, rho in ((100, .59), (200, .73), (400, .86)):
    x = share(8 * size / DIM, M, r_any)
    check(f"{size} B: share {rho} for any pins", abs(x - rho) < .006, f"{x:.3f}")
print("Least bytes per signature, in kB, with pieces of 750 B: free call; form of the lemma for any pins; Gaussian form")
for f, scale, printed in ((1, 1, (11.5, 18, 21)), (1, .86, (7.8, 12, 13.9)), (2.21, 1, (43, 74, 86)), (2.21, .86, (24.5, 41, 47))):
    x = b * scale * sqrt(f)
    at_least(f"F = {f}, {scale} b0, free", attempts(x, [1] * T) * PIECE / 1e3, printed[0])
    for r, a, sizes in ((r_any, printed[1], (200, 250, 300, 350)), (r_gauss, printed[2], (300, 350, 400, 450, 500, 550))):
        at_least(f"F = {f}, {scale} b0, {r.__name__}", min(pinned(x, s, r) * (PIECE + s) for s in sizes) / 1e3, a)
for f, scale, a in ((1, 1, 12), (2.21, .86, 26)):
    at_least(f"F = {f}, {scale} b0, if the image counts among the bits ahead", min(pinned(b * scale * sqrt(f), s, r_gauss) * s for s in (750, 800, 900)) / 1e3, a)


def shaped(size, rng):                          # the share of a score that pins reach if they follow the spectrum of the key part
    lam = np.repeat(rng.gamma(1, 1, (128, 11)) @ np.array(W), 2)
    grid = np.linspace(1 / M, 1 - 1e-4, 2000)
    bits = np.array([r_gauss(x, M) for x in grid])
    best = lambda mu: (lam[:, None] * grid - mu * bits).argmax(1)
    i = best(brentq(lambda mu: bits[best(mu)].sum() - 8 * size, 1e-5, 50))
    return lam @ grid[i] / lam.sum()


rng = np.random.default_rng(1)
about("pins that follow the spectrum, 200 B: share 0.56", np.mean([shaped(200, rng) for _ in range(20)]), .563, .01)


def unequal(j, r1, r2, m=16):                   # least -1/2 log det R over R with unit diagonal over a a^T
    a = np.sqrt(np.array([r1] * j + [r2] * (m - j))) + 1e-9

    def mat(x):
        r = np.full((m, m), x[1])
        r[:j, :j], r[j:, j:] = x[0], x[2]
        np.fill_diagonal(r, 1)
        return r
    obj = lambda x: -np.log2(np.linalg.det(mat(x))) / 2 if np.linalg.eigvalsh(mat(x))[0] > 0 else 1e6
    return minimize(obj, [r1, sqrt(r1 * r2), r2], method="SLSQP", options={"ftol": 1e-12, "maxiter": 300},
                    constraints=[{"type": "ineq", "fun": lambda x: 1 - a @ np.linalg.solve(mat(x), a)}]).fun


for rho in (.3, .5, .7, .85):
    low = min(unequal(j, r1, (16 * rho - j * r1) / (16 - j)) for j in (1, 4, 8, 12, 15) for r1 in np.linspace(0, rho, 6) if 16 * rho - j * r1 < .999 * (16 - j))
    about(f"two levels of shares with mean {rho} take no fewer bits", low, r_gauss(rho, M), 1e-4)



def index(rho):                                 # bits of an index into a public list, as in Proposition 3 on joint engines
    return min(70 + (70 + DIM * (s / 2 * log(1 / (1 - rho), 2) - log(1 - s * s * rho, 2) / 2)) / s for s in np.linspace(.05, .95, 91))


about("an index that pins 0.75: 540 bits", index(.75) * M / 16, 540)
about("an index that pins 0.9: 730 bits", index(.9) * M / 16, 730)
about("the cut on a listed latent, kB per signature: 46", min(cut(b * sqrt(T / x)) * (PIECE + (M - 1) * index(x) / 8) for x in np.linspace(.5, .95, 46)) / 1e3, 46, .03)

print("One round after the challenges, up to 4,096 challenges")
about("the chance of a pass that is not named, in bits", log(eta(b, 4096), 2), -36.6, .005)
at_least("17 signers: 2.4", one_round(B0, 4096), 2.4)
at_least("the same up to 2^60 challenges: 2.3", one_round(B0, 2.0 ** 60), 2.3)
at_least("F = 2.21: 5.2", one_round(B0 * sqrt(2.21), 4096), 5.2)
# Two challenges lie at squared distance 2 tau - 2 <c, c'>, which is under tau from an inner product of 25 on. They share j places, and the signs agree on i of them.
TAU = 45 if CONTROLS else 49
near = sum(comb(TAU, j) * comb(256 - TAU, TAU - j) * comb(j, i) / 2 ** j for j in range(TAU + 1) for i in range(j + 1) if 2 * (2 * i - j) > TAU) / comb(256, TAU)
check("hashed challenges miss the distance with chance under 2^-28, by a union over the pairs of 4,096", -29 < log(near * comb(4096, 2), 2) <= -28, f"2^{log(near, 2):.1f} a pair, 2^{log(near * comb(4096, 2), 2):.1f}")

print("A hidden additive coin on D values: bytes per attempt at the best step")
BB = T * B0


def point(sign, step, window):
    def k(s):
        s, a = sign * s, 1 + sign * s
        place = log(-expm1(-a * window) / a / -expm1(-window)) if abs(a) > 1e-9 else log(window / -expm1(-window))
        return (s + s * s) * BB * BB / 2 + (T - 1) * log(expm1(s * step) / (s * step)) + place
    d = 1e-4
    k1 = lambda s: (k(s + d) - k(s - d)) / (2 * d)
    k2 = lambda s: (k(s + d) - 2 * k(s) + k(s - d)) / d ** 2
    return k1(brentq(lambda s: k(s) - s * k1(s) - log(s * sqrt(2 * pi * k2(s))) - log(2.0 ** -65), .5, 60))


def coin(m, step, window):
    level = point(1, step, window)
    if m * step - level < point(-1, step, window):
        return 1e18
    return -expm1(-m * step) / (exp(-level) * -expm1(-window) * (step / -expm1(-step)) ** (T - 1))


for m, printed in ((32, 5.7), (64, 7.5), (128, 9.7), (4096, 18.6)):
    step = min((coin(m, s, w), s) for s in np.geomspace(.002, 1.2, 40) for w in (.5, 1, 1.5, 2, 3, 4))[1]
    p = np.exp(-step * np.arange(m))
    p /= p.sum()
    about(f"D = {m}", (M - 1) * float(-(p * np.log2(p)).sum()) / 8, printed, .02)

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
