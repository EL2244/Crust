"""Margins of the narrow test.

Run:  python3 narrow_test_moment.py

It defines the moment bound of the narrow test over margins, orders, cells and honest openers, with the key check that gives its lambda, level and energy.
It checks the bound by controls: the tails of a shift over the margin, draws against the sum over cells, the bound lost when a rule is dropped, and the grid of offsets. Sums run in double precision, and the offset runs over a grid. Lengths are in units of x = 16 w unless said.
"""
import sys
from functools import lru_cache
from math import comb, factorial, log, log2, sqrt

import numpy as np

Q, TESTS, KAPPA, bad = 8380417, 0.57 * 2.0 ** 69, 64, []      # TESTS: 2^69 attempts times the chance that the honest bits are 1


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def below(x, n, cell):
    """The chance that n uniform integers of [0, cell) sum to under x."""
    x, out = np.clip(x, 0, n * (cell - 1) + 1), 0
    for k in range(n + 1):
        y = np.maximum(x - k * cell, 0)
        out = out + (-1) ** k * comb(n, k) * np.prod([(y + i) / cell for i in range(n)], 0)
    return out / factorial(n)


def mass(lo, hi, n, cell):
    end = n * (cell - 1) + 1      # read the upper half from its own end
    return np.maximum(np.where(lo + hi > end, below(end - lo, n, cell) - below(end - hi, n, cell), below(hi, n, cell) - below(lo, n, cell)), 0)


@lru_cache(None)
def G(reach, order, cell, honest, coin, strip, grid):
    """The moment less 1 of one place whose shift passes the margin by a = 1, ..., reach, at the worst offset. A sum of cells that wraps moves the offset by one.
    A grid of 24 offsets is too coarse for two honest openers, and that of 480 for one."""
    R, out = 16 * np.arange(1, reach + 1)[:, None, None], 0
    s = np.arange(-honest - 1, int((strip + R.max()) / cell) + 2)[None, None, :] * cell + (np.arange(grid) * cell // grid)[None, :, None]
    for w in range(honest):
        q = coin + (1 - coin) * mass(w - s, w + strip - s, honest, cell)
        r = (1 - coin) * mass(w + strip - s, w + strip + R - s, honest, cell)
        with np.errstate(all="ignore"):
            out = np.maximum(out, np.nan_to_num(np.where(r > 0, q * np.expm1(order * np.log1p(r / q)) - r, 0), nan=np.inf))
    return out.sum(2).max(1) * cell / (Q - 1)


def xi(values, m, order, bits, honest, coin, lam, level, energy, grid=480):
    top = 49 * (values - 1) / 2
    a, most = np.arange(1, top - m + 1), int(energy / m ** 2)
    g = G(len(a), order, (Q - 1) >> bits, honest, coin / most, 32 * m + KAPPA, grid)
    tail = 1536 * level ** 49 / np.cosh(lam * (m + a))
    S = np.maximum.accumulate(energy / (m + a) ** 2 * g)
    with np.errstate(all="ignore"):
        second = np.nan_to_num(np.append(tail[:-1] - tail[1:], tail[-1]) * (np.expm1(S) - S), nan=np.inf).sum()
    return 1536 * (g / np.cosh(lam * (m + a))).max() * level ** 49 + second


def weights(values, lam):
    """Integer weights over cosh(lam |s|), in units of 1/64."""
    return np.ceil(64 * np.cosh(lam * np.abs(np.arange(values) - (values - 1) / 2))).astype(int)


TW = np.exp(1j * np.pi * np.arange(256) / 256)
auto = lambda x: (np.fft.ifft((np.abs(np.fft.fft(x * TW)) ** 2).sum(-2)) * np.conj(TW)).real


def key_check(values, lam, z=2.5, wide=3.8, keys=4000):
    """Bounds of the check (weight of a polynomial, a_0, each |a_d|), its pass rate, the level and the energy that it gives."""
    w, var = weights(values, lam), (values ** 2 - 1) / 12
    s = np.arange(values) - (values - 1) / 2
    tau = int(256 * w.mean() + z * 16 * w.std())
    a0, L = int(1536 * var + 3 * sqrt(1536) * (s ** 2).std()), int(wide * sqrt(1536) * var)
    k = np.random.default_rng(values).integers(0, values, (keys, 6, 256))
    c = auto(s[k])
    ok = (w[k].sum(2).max(1) <= tau) & (c[:, 0] <= a0 + 0.01) & (np.abs(c[:, 1:128]).max(1) <= L + 0.01)
    return tau, a0, L, ok.mean(), tau / 256 / 64, 49 * a0 + 2 * sqrt(1700 * 127) * L


def shifts(values, m, power):
    """The sum over 1,536 places of the mean of (|shift| - m)^power on shifts over m, in the mean over keys and in units of w."""
    p = np.array([1.0])
    for _ in range(49):
        p = np.convolve(p, np.ones(values) / values)
    at = np.arange(len(p)) - 49 * (values - 1) / 2 - m
    return 3072 * (p[at > 0] * at[at > 0] ** power).sum()


def loss(values, m, order, bits, honest, lams, tests=TESTS, grid=480):
    """Lambda' over the order, at the best lambda of the list, each with its own key check."""
    return min((tests * xi(values, m, order, bits, honest, 1 / 64, lam, *key_check(values, lam, keys=1)[4:], grid) / order, round(float(lam), 2)) for lam in lams)


LAMS = np.arange(0.7, 1.72, 0.05)


def least(values, order, bits, honest, coin):
    top = 49 * (values - 1) / 2
    checks = {lam: key_check(values, lam, keys=1) for lam in LAMS}
    for m in np.arange(int(0.78 * top), top) + top % 1:
        x, lam = min((xi(values, m, order, bits, honest, coin, lam, c[4], c[5]), lam) for lam, c in checks.items())
        if x < 0.2 * order / TESTS:
            return m, lam, x, (128 + TESTS * x / order / log(2)) * order / (order - 1) - 128
    return None


print("1. Controls")
tails = lambda values, m: [round(log2(x), 1) for x in (shifts(values, m, 0), shifts(values, m, 1) * 16 / Q)]
print("   in the mean over keys, log2 of the chance of a shift over the margin and of a crossing:", [(v, m, *tails(v, m)) for v, m in ((8, 132.5), (8, 141.5), (8, 142.5), (9, 161))])
check("shifts over 142.5 come once in 2^66.0 attempts and crossings once in 2^84.4; one unit less misses both", tails(8, 142.5) == [-66.0, -84.4] and min(tails(8, 141.5)[i] - tails(8, 142.5)[i] for i in (0, 1)) > 1)
print("   crossings at 142.5 over 2^69 attempts, of which 0.57 have all honest bits at 1: 2^%.1f" % log2(TESTS * shifts(8, 142.5, 1) * 16 / Q))
check("133.5 is the least margin that a shift reaches with chance under 2^-53", shifts(8, 132.5, 0) < 2.0 ** -53 < shifts(8, 131.5, 0))
rng = np.random.default_rng(1)
cell, strip, R, coin, order, n = 4092, 1500, 400, 0.05, 3, 4000000
x, o = rng.integers(0, cell, (2, n)), 1200
s = rng.integers(-3, 5, n)
psi = s * cell + o + x.sum(0)
found = 0.0
for v in range(-3, 5):
    y = psi[s == v]
    q0 = coin + (1 - coin) * ((y >= 0) & (y < strip)).mean()
    r0 = (1 - coin) * ((y >= strip) & (y < strip + R)).mean()
    found += (q0 * ((1 + r0 / q0) ** order - 1) - r0) * cell / (Q - 1)
ss = np.arange(-3, 5) * cell + o
q0 = coin + (1 - coin) * mass(-ss, strip - ss, 2, cell)
r0 = (1 - coin) * mass(strip - ss, strip + R - ss, 2, cell)
check("draws return the sum over cells within 1%", abs(found / ((q0 * ((1 + r0 / q0) ** order - 1) - r0).sum() * cell / (Q - 1)) - 1) < 0.01)
c = key_check(8, 0.9)
show = lambda x: "none" if not np.isfinite(x) else "2^%.1f" % log2(x)
row = [xi(8, 142.5, 64, *k, 0.9, c[4], c[5]) for k in ((7, 3, 1 / 64), (7, 3, 1e-300), (7, 1, 1 / 64), (13, 3, 1 / 64))]
print("   eight values, m = 142.5, order 64: as built %s; no coin %s; one honest opener %s; cells of 13 bits %s" % tuple(map(show, row)))
check("the bound holds as built, and is lost with no coin, with one honest opener and with fine cells", row[0] < 2.0 ** -64 and all(not x < 2.0 ** -30 for x in row[1:]))

grids = lambda *k: [loss(*k, grid=n)[0] for n in (24, 480, 4800)]
fine = [grids(*k) for k in ((8, 142.5, 64, 7, 3, [0.9]), (9, 161, 64, 7, 3, [0.85]), (8, 142.5, 64, 6, 2, [0.9]), (8, 152.5, 64, 7, 2, [1.0]))]
print("   on grids of 24, 480 and 4,800 offsets: " + "; ".join("%.3g, %.3g, %.3g" % tuple(y) for y in fine))
check("a grid ten times finer moves the first three by under 1%, and 24 offsets pass a setting with two openers that finer grids refuse", all(y[2] / y[1] < 1.01 for y in fine[:3]) and fine[3][0] < 0.25 < fine[3][1])
sys.exit(1 if bad else 0)
