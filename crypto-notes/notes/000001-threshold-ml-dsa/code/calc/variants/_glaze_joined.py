"""The rows of proofs/glaze-joined.md and the programs behind them: derived numbers, scores and budget, slack, ripple, key check,
format pass, layouts of the argument and of the pool."""
import functools
import math
import os
import re
import sys
from collections import namedtuple
from fractions import Fraction
from importlib import import_module
from math import ceil, comb, exp, log, log2, sqrt

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import mpmath as mp
import numpy as np
from scipy import optimize, stats
from scipy.special import erfc, gammaln, logsumexp, ndtr, ndtri

import _glaze_joined_passes as measured
import _glaze_key_rows as keys
from _glaze_rows import F65, F87, NARROW, Q, WIDE

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "moulin"))
costs = import_module("costs")

P, LN2 = 240 * Q * 2 ** 13 + 1, log(2)
UNIT = LN2 / (3 * 2 ** 37)
STEP, W, R1, NORM, QA = 2 ** 21 * UNIT, 3.5, 2.0 ** -14, 4101, 2.0 ** 72
BETA, CUT = NORM / 4096, 2 ** 20
TABLES = open(os.path.join(HERE, "..", "..", "glaze", "core", "src", "tables.rs")).read()
table = lambda name: [int(x) for x in re.search(r"pub const %s: \[\w+; \d+\] = \[(.*?)\];" % name, TABLES, re.S).group(1).replace(",", " ").split()]
ENDS, LOW, HIGH = np.array(table("ENDS"), float) / 2 ** 64, np.array(table("LOW")) / 1024, np.array(table("HIGH")) / 1024
CHANCE = np.array([1 / 32] * 31 + [1 / 1024] * 32)
LEAN = open(os.path.join(HERE, "..", "..", "..", "proofs", "glaze-lean.md")).read()
COMBS = {128: table("COMB"), 64: [int(x) for x in re.search(r"\x60{3}text\n(.*?)\x60{3}", LEAN, re.S).group(1).split()]}
SUP = {128: 1.0041, 64: 1.0078}
BETAS, HASH = {"65": 196, "87": 120}, {"65": 48, "87": 64}


class Row(namedtuple("Row", "no fmt t n signers dev1 dev2 dev0 b5 m1 slack comb d0 level chain k bar blocks")):
    """B in units of 10^-5, D_0 in 10^-4, the level in thousandths of a nat, the slack in units of the score."""
    widths = property(lambda r: WIDE if r.fmt == F65 else NARROW if r.no < 220 else (700, 450))
    m = property(lambda r: r.n - r.t + 1)
    honest = property(lambda r: range(r.signers - r.t + 1, min(r.signers, r.m) + 1))
    sizes = property(lambda r: (256 * r.fmt.l, 256 * r.fmt.k))
    scale = property(lambda r: math.lcm(*range(1, min(r.m, r.signers) + 1)))
    wide = property(lambda r: STEP * r.m1)
    name = property(lambda r: "%s, %d of %d, %d sign" % (r.fmt.name, r.t, r.n, r.signers))
    rests = property(lambda r: r.signers * comb(r.n, r.signers))

    @property
    def variances(r):
        """Sigma_0 on the first part, the second part and the centred row."""
        cut = Fraction(4092 ** 2, 12) + 256
        return Fraction(r.dev1 ** 2, r.signers) - 256, Fraction(r.dev2 ** 2, r.signers) - cut, Fraction(r.dev0 ** 2, r.signers) - cut

    draw_variances = property(lambda r: r.variances[:2])
    omega2 = property(lambda r: max(1200 ** 2 / r.variances[1], 32 * r.fmt.smooth ** 2 / r.variances[0]))

    @property
    def derived(r):
        """m0, the scale S times 2^64, and b."""
        one, l2 = 2 ** 64, 12786308645202655660
        m0 = -(-4017 * r.b5 // 10 ** 6)
        s = (6 * 2 ** 21 * one * one) // (m0 * l2)
        return m0, s, (s * r.b5 // 10 ** 5) >> 64

    big_b = property(lambda r: float(Fraction(r.derived[2] * 2 ** 64, r.derived[1])))
    n1 = property(lambda r: -(-r.derived[2] * 25998000 // CUT))

    @property
    def rest(r):
        """The variance of a rest over rho^2."""
        return 1.0 if r.n == r.t else float(keys.rest(r.t, r.n, *keys.read(keys.ROWS[r.t, r.n]), signers=r.signers))


ROWS = [
    Row(201, F87, 7, 10, 7, 97500, 24000, 50000, 4646, 160, 911000000, 128, 164, 1141, 9, 3, 1008, 5461),
    Row(202, F87, 13, 19, 13, 105000, 25500, 50000, 6497, 160, 1167000000, 128, 162, 2196, 12, 9, 988, 5461),
    Row(203, F87, 17, 25, 17, 107500, 26500, 55000, 7438, 157, 1305000000, 128, 160, 2883, 14, 18, 958, 2730),
    Row(204, F87, 13, 19, 19, 102500, 24500, 55000, 3299, 67, 746000000, 128, 0, 1354, 10, 4, 1000, 4096),
    Row(205, F87, 17, 25, 25, 102500, 24500, 50000, 3670, 62, 788000000, 128, 0, 1733, 11, 6, 1000, 5461),
    Row(206, F87, 17, 17, 17, 100000, 25000, 50000, 5013, 106, 959000000, 128, 161, 1945, 11, 7, 996, 4681),
    Row(207, F87, 5, 5, 5, 95000, 23500, 45000, 3146, 129, 730000000, 128, 163, 647, 8, 2, 1010, 8192),
    Row(211, F65, 7, 10, 7, 117500, 27000, 55000, 9225, 320, 1577000000, 128, 163, 2262, 13, 10, 988, 4915),
    Row(212, F65, 13, 19, 13, 130000, 29500, 60000, 12893, 321, 2145000000, 64, 260, 4335, 18, 79, 895, 622),
    Row(213, F65, 17, 25, 17, 135000, 31000, 60000, 14828, 315, 2450000000, 64, 0, 5692, 22, 306, 795, 160),
    Row(214, F65, 17, 25, 25, 125000, 28500, 55000, 7328, 126, 1288000000, 64, 0, 3436, 16, 32, 946, 1536),
]
# A narrower key, of widths (0.7, 0.45), in ML-DSA-87's format.
NARROWER = [
    Row(221, F87, 17, 25, 17, 102500, 25000, 55000, 5480, 115, 1023000000, 128, 161, 2128, 12, 9, 996, 5461),
    Row(222, F87, 13, 19, 13, 100000, 24500, 50000, 4745, 117, 923000000, 128, 162, 1606, 10, 5, 1000, 3276),
    Row(223, F87, 7, 10, 7, 97500, 23500, 50000, 3429, 118, 761000000, 128, 163, 842, 8, 2, 1010, 8192),
    Row(225, F87, 17, 25, 25, 100000, 24000, 50000, 2556, 44, 670000000, 128, 0, 1212, 9, 3, 1008, 5461),
]

# ---- scores
constant = lambda b, t: 128.5 * np.log1p(t) - b * b / (2 * (1 + t))
honest_mgf = lambda s, b, t: s * constant(b, t) - 128.5 * np.log(1 + s * t) + s * s * b * b / (2 * (1 + s * t)) + (s * s - s) * R1 * R1 / 2
LOG_CU = gammaln(128.5) - gammaln(128) - log(math.pi) / 2


def cheater_mgf(s, b, t, side, margin, bits=13, nodes=40):
    """ln E exp(s a) for one cheater's largest (side 1) or least (side -1) score, by Lemma W3."""
    s, (gx, gw) = np.atleast_1d(s), np.polynomial.legendre.leggauss(nodes)
    k, dev, z, parts = BETA * b, sqrt(math.pi / 2) * BETA * b * 2.0 ** -bits, side * np.atleast_1d(s), []
    for c, lo, hi in zip(CHANCE, LOW, HIGH):
        kinks = [t * lo / k, t * hi / k] if side > 0 else [t * (lo + hi) / 2 / k]
        e = sorted({-1.0, -0.9, -0.7, -0.45, -0.2, 0.0, 0.2, 0.45, 0.7, 0.9, 1.0, *[x for x in kinks if x < 1]})
        u = np.concatenate([(a + y) / 2 + (y - a) / 2 * gx for a, y in zip(e, e[1:])])
        w = np.concatenate([(y - a) / 2 * gw for a, y in zip(e, e[1:])])
        x = k * u
        if side < 0:
            y = np.minimum(lo * x - t * lo * lo / 2, hi * x - t * hi * hi / 2)
        else:
            r = np.clip(x / t, lo, hi) if t > 0 else np.where(x > 0, hi, lo)
            y = r * x - t * r * r / 2
        g = (np.exp((z * hi * dev) ** 2 / 2) * erfc(-z * hi * dev / sqrt(2)) + np.exp((z * lo * dev) ** 2 / 2) * erfc(z * lo * dev / sqrt(2))) / 2
        v = np.outer(s, y) + np.log(w) + LOG_CU + 127 * np.log1p(-u * u) + log(c)
        top = v.real.max(1)
        parts.append((top, g * np.exp(v - top[:, None]).sum(1)))
    top = np.max([a for a, _ in parts], 0)
    return top + np.log(sum(v * np.exp(a - top) for a, v in parts)) + s * (constant(b, t) + side * margin)


def outside(b, t):
    """E[exp(theta); radius beyond the ends] for one honest signer."""
    s = 1 + t
    return float(stats.ncx2.cdf(s * ENDS[0] ** 2, 257, b * b / s) + stats.ncx2.sf(s * ENDS[-1] ** 2, 257, b * b / s))


class Budget:
    """Q_a times the three parts of Z - 1, and the tails of the totals, for s signers at B, t, a margin and a comb."""

    def __init__(self, s, b, t, margin, points, bits=13, line=0.0, nodes=40):
        self.s, self.b, self.t, self.points = s, b, t, points
        w = np.linspace(0, 14 / (b * sqrt(s)), 141)
        self.z, self.dw = 9.4 / (b * sqrt(s)) + line + 1j * w, w[1]
        r = np.exp((1 - self.z) * LN2)
        self.kernel = np.exp(np.outer(self.z, np.array(COMBS[points]) * UNIT)).mean(1) * r / (1 - r) / self.z / 2
        self.up = cheater_mgf(self.z, b, t, 1, margin, bits, nodes)
        g = np.concatenate([np.linspace(1.5, 60, 60), np.linspace(63, 480, 60)])
        self.g, self.gd = g, g[g * t < 0.9]
        self.high, self.low = cheater_mgf(g, b, t, 1, margin, bits, nodes).real, cheater_mgf(-self.gd, b, t, -1, margin, bits, nodes).real
        self.one, self.out = float(cheater_mgf(1.0, b, t, 1, margin, bits, nodes)[0].real), outside(b, t)

    def above(self, h):
        return h * honest_mgf(self.g, self.b, self.t) + (self.s - h) * self.high

    def below(self, h):
        return h * honest_mgf(-self.gd, self.b, self.t) + (self.s - h) * self.low

    def parts(self, level, n, h):
        f = (np.exp(h * honest_mgf(self.z, self.b, self.t) + (self.s - h) * self.up - self.z * level) * self.kernel).real
        first = (f.sum() - f[0] / 2 - f[-1] / 2) * self.dw / math.pi
        second = exp(min((self.below(h) + self.gd * (level + W - n * LN2)).min() - n * LN2, 0))
        return QA * first, QA * second, QA * SUP[self.points] * h * exp((self.s - h) * self.one - level) * self.out

    def total(self, level, n, hs):
        return (1 + 1e-5) * max(sum(self.parts(level, n, h)) for h in hs)

    def tails(self, level, n, h):
        """log2 of the split abort on totals, and of the mass of the terms K < -40."""
        up, down = lambda x: (self.above(h) - self.g * x).min(), lambda x: (self.below(h) + self.gd * x).min()
        wrap = logsumexp([up(level + P * UNIT - n * LN2), down(level + W - P * UNIT), up(11.4) - n * LN2, down(-12.1) - n * LN2])
        deep = (self.above(h) - self.g * level + 40 * LN2 * (1 - self.g) - np.log1p(-np.exp((1 - self.g) * LN2))).min()
        return wrap / LN2, deep / LN2


# ---- the slack
def _bins(per):
    e = np.concatenate([[ENDS[0]], np.arange(int(ENDS[0] * per) + 1, int(ENDS[-1] * per) + 1) / per, [ENDS[-1]]])
    chi = stats.chi(257)
    return e[1:, None], np.log(np.where(e[:-1] > 16, chi.sf(e[:-1]) - chi.sf(e[1:]), chi.cdf(e[1:]) - chi.cdf(e[:-1])))


BINS, YS = _bins(64), 160 * np.arange(1, 81) / 80


def slack_fails(b, s, m0, t, slack, bits=13):
    """log2 of the bound of "Fixed point" in proofs/glaze.md on a gap past the slack (nats), with the term of the square."""
    r, mass = BINS
    r2, bias, x = r + 2.0 ** -11, 0.227 * 2.0 ** -14, YS / (2 * sqrt(257))
    room = slack - m0 * HIGH[-1] * 1024 * UNIT / 2 - 2.0 ** -29 - 2 * UNIT - t * (r + 2.0 ** -12) * 2.0 ** -11
    se, sa = r2 * b * 2.0 ** -12 * (1 + bias) / sqrt(12), (b * 2.0 ** -11 + r / s + bias * r2 * b) / sqrt(257)
    rest, lam = (r2 * b * (4096 + sqrt(257) / 2) * 2.0 ** -(12 + bits)) ** 2 / 4 + 2.0 ** -28, YS / ((se + sa) * sqrt(12))
    e = (se / (se + sa) * 257 * np.log(np.sinh(x) / x) + lam * lam * (sa * (se + sa) + rest) / 2 - lam * room).min(1)
    return (logsumexp(mass + np.minimum(e, 0)) + LN2) / LN2


def margin(b, m0, slack):
    """The margin of Lemma 3: the slack, the remainder of the cut and the move of Lemma R."""
    return slack + (m0 * HIGH[-1] * 1024 / 2 + 1) * UNIT + HIGH[-1] * b * BETA * 2.1e-5


row_margin = lambda r: margin(r.big_b, r.derived[0], r.slack * UNIT)
row_budget = lambda r, **k: Budget(r.signers, r.big_b, r.wide, row_margin(r), r.comb, **k)


# ---- the ripple (Lemma W2), with one factor for each of h honest signers
@functools.cache
def log_c(points, top=400):
    mp.mp.dps = 50
    w = [mp.exp(j * mp.log(2) / (3 * 2 ** 37)) for j in COMBS[points]]
    return np.array([float(mp.log(abs(mp.fsum(a * mp.expjpi(-mp.mpf(2 * k * j) / (3 * 2 ** 37)) for a, j in zip(w, COMBS[points]))) / mp.fsum(w)))
                     for k in range(1, top + 1)])


PHI = 2 * math.pi * np.arange(1, 401) / LN2
STEPS = np.concatenate([np.geomspace(1e-9, 1e-2, 60, endpoint=False), np.linspace(1e-2, 1, 400)])


def log_eps(s, om, t, b, d0, points, h=1):
    v = (PHI * t / (1 + t)) ** 2
    n = int((1 + s * (1 + t) * np.sqrt(v) / 2 <= 1 / om).sum())
    if not n:
        return math.inf
    v, phi, x = v[:n, None], PHI[:n], om + (1 - om) * STEPS[None, :]
    f = lambda y: y / (1 + v * y * y + s * (1 + t) * v * y * (1 - y))
    f0, y = f(np.full((1, 1), om)), np.concatenate([np.full((1, 1), om), x], 1)
    slope = ((f(x) - f0) / (x - om)).min(1)
    log_u = (-np.log1p(v * y * y) / 4 - np.log1p(s * v * y * (1 - y) / (1 + v * y * y)) / (2 * s)).max(1)
    log_x = -phi ** 2 / (2 * (1 + t) ** 3) * (b * b * f0[:, 0] + slope * max(d0 * d0 - om * b * b, 0))
    terms = LN2 + log_c(points)[:n] + h * (256 * log_u - np.log1p(v[:, 0]) / 4 + log_x)
    return float(np.logaddexp(np.logaddexp.accumulate(terms), log(2 * 2266) + h * log_x).min())


def ripple(om, t, b, d0, points, h=1):
    """log2 of eps[2], and of the chance of the event B."""
    value = lambda s: s * (22 + log_eps(s, om, t, b, d0, points, h) / LN2)
    grid = np.geomspace(2, 200, 21)
    i = min(range(len(grid)), key=lambda j: value(grid[j]))
    return log_eps(2, om, t, b, d0, points, h) / LN2, min(value(s) for s in np.linspace(grid[max(i - 1, 0)], grid[min(i + 1, 20)], 21))


row_ripple = lambda r, **k: ripple(float(r.omega2), r.wide, r.big_b, k.get("d0", r.d0) / 1e4, r.comb, k.get("h", r.honest[0]))

# ---- the key check, on the values of Gamma at the roots
COS = np.cos(np.pi * np.outer(4 * np.arange(128) + 1, np.arange(128)) / 256)
BACK = COS * np.where(np.arange(128) > 0, 2.0, 1.0)


def needs(gamma, r):
    """For each line of 128 values of Gamma, the square of B that the check on kappa and the check on Gamma need."""
    s, t = r.derived[1] / 2 ** 64, r.wide
    target = s * sqrt(1 + t) * np.sqrt(np.maximum(gamma / (1 - float(r.omega2)), 2.0 ** -20))
    kappa = np.rint(target @ COS / 128)
    kappa[:, 1:] = np.clip(kappa[:, 1:], -364, 364)
    values = kappa @ BACK.T
    square = (values + (np.ceil((target - values).max(1)) + 1)[:, None]) ** 2
    bound = lambda x: r.fmt.tau * x.mean(1) + r.fmt.spread * x.std(1)
    return np.maximum(bound(square) / s ** 2, (1 + t) * bound(gamma) + (r.d0 / 1e4) ** 2)


def gamma_weights(r, more=1.0):
    rounding = 1 / (12 * r.scale ** 2) if r.n > r.t else 0
    a, b = (more * r.rest * (w / 1000) ** 2 + rounding for w in r.widths)
    v = [float(x) for x in r.variances]
    return [(r.fmt.l, 256 * a / v[0]), (r.fmt.k - 1, 256 * b / v[1]), (1, 256 * b / v[2])]


def key_fails(r, count=60000, seed=1, more=1.0, step=1 / 1024, cap=3.2):
    """Importance sampling with exact weights, as in _glaze_key_check.py, for three widths. It gives a function of B: the
    union bound over all rests on a failed key, and its standard error, at the row's scale."""
    parts = gamma_weights(r, more)
    mean, top = sum(a * w for a, w in parts), max(w for _, w in parts)
    x = (np.arange(round(14 / step)) + 0.5) * step
    edges = np.arange(len(x) + 1) * step
    cell = lambda a, w: np.diff(stats.gamma.cdf(edges, a, scale=w / mean))
    half = lambda a, w: np.diff(stats.gamma.cdf(np.maximum(edges - step / 2, 0), a, scale=w / mean))
    density = np.convolve(np.convolve(cell(*parts[0]), half(*parts[1]))[:len(x)], half(*parts[2]))[:len(x)]
    base = np.log(np.maximum(density / density.sum(), 1e-300))
    tilt = lambda a, b: np.where(x < cap, a * x + b * x * x, a * cap + b * cap * cap + min(a + 2 * b * cap, 0.8 * mean / top) * (x - cap))
    rng = np.random.default_rng(seed)

    def proposal(shift):
        mass = np.exp(base + shift - (base + shift).max())
        cdf = np.cumsum(mass / mass.sum())
        cdf[-1] = 2.0
        return cdf, shift - (base + shift).max() - log(mass.sum())

    draw = lambda p, shape: np.searchsorted(p[0], rng.random(shape), side="right")
    score = lambda i: needs((i + rng.random(i.shape)) * step * mean, r)
    a = b = 0.0
    for turn in range(30):
        p = proposal(tilt(a, b))
        i = draw(p, (6000, 128))
        value = score(i) / r.big_b ** 2
        level = min(np.quantile(value, 0.9), 1.0)
        best = i[value >= level]
        w = -p[1][best].sum(1)
        w = np.exp(w - w.max())
        first, second = (w @ (np.minimum(x[best], cap) ** j).mean(1) / w.sum() for j in (1, 2))
        cost = lambda y: -proposal(tilt(*y))[1][0] + tilt(*y)[0] - y[0] * first - y[1] * second
        y = optimize.minimize(cost, [a, b], method="Nelder-Mead", options=dict(xatol=1e-5, fatol=1e-10)).x
        a, b = 0.7 * y[0] + 0.3 * a, 0.7 * y[1] + 0.3 * b
        if level == 1.0 and turn > 10:
            break
    tilts = [proposal(tilt(f * a, f * b)) for f in (1, 0.8, 0.6)]
    heavy = proposal(np.where((x > 1.5) & (x < 9), -0.35 * x, -60.0) - base)
    shares, values, weights = np.array([0.5, 0.1, 0.1, 0.15, 0.15]), [], []
    for _ in range(count // 20000):
        kind, i = rng.choice(5, 20000, p=shares), np.empty((20000, 128), np.int64)
        for k, j in enumerate((0, 1, 2, 1, 2)):
            mine = np.flatnonzero(kind == k)
            i[mine] = draw(tilts[j], (len(mine), 128))
            if k > 2:
                i[mine, rng.integers(0, 128, len(mine))] = draw(heavy, len(mine))
        ratio = [p[1][i].sum(1) for p in tilts]
        ratio += [ratio[j] + np.log(np.exp(heavy[1][i] - tilts[j][1][i]).mean(1)) for j in (1, 2)]
        weights.append(np.exp(-np.logaddexp.reduce(np.log(shares)[:, None] + np.array(ratio))))
        values.append(score(i))
    values, weights = np.concatenate(values), np.concatenate(weights)

    def at(big_b):
        w = weights * (values > big_b ** 2)
        return r.rests * w.mean(), r.rests * w.std() / sqrt(len(w))
    return at


# ---- the format pass
def _basis(x, y):
    x, y = np.asarray(x) / 1e4, np.asarray(y) / 1e4
    return np.stack([x ** 0 * y ** 0, x, x * x, x ** 3, y, y * y, y ** 3, x * y, x * y * y, x * x * y], -1)


@functools.cache
def _fit(name, centrings, moves, first):
    h, d = (np.array(getattr(measured, a + name), float) for a in ("SECOND_", "CENTRED_"))
    a, b = (np.array(measured.FAILS[int(name), centrings, m]) / 1e5 for m in (moves, 0))
    z = -ndtri(np.clip((1 - first) * a + first * b, 3e-6, 1)).ravel()
    w = 1 / (1 + 20 * np.maximum(z - 3, 0) ** 2)
    return np.linalg.lstsq(_basis(np.repeat(h, len(d)), np.tile(d, len(h))) * w[:, None], z * w, rcond=None)[0]


@functools.cache
def _quarters(name, centrings, moves):
    q = measured.QUARTERS[int(name), centrings, moves]
    h, d = np.repeat(list(q), 4), np.tile(measured.QUARTER_COLUMNS, len(q))
    f = np.array([x for v in q.values() for x in v], float) + 0.3
    keep = f.mean(1) > 20
    return np.linalg.lstsq(_basis(h, d)[keep][:, :5], np.log(f / f.mean(1, keepdims=True))[keep], rcond=None)[0], h[keep].min()


def hints(fmt, rule, dev2, dev0, k=None, each=None):
    """The chance that the hints pass. With a block of k attempts that pass the test with chance each, the caller takes the
    passing attempt of least score."""
    fail = 1 - float(ndtr(_basis(dev2, dev0) @ _fit(fmt.name, *rule)))
    if k:
        c, least = _quarters(fmt.name, *rule[:2])
        share = np.exp(_basis(max(dev2, least), dev0)[:5] @ c)
        over = lambda x: ((1 - each * x) ** k - (1 - each) ** k) / (1 - (1 - each) ** k)
        fail *= sum((over(j / 4) - over((j + 1) / 4)) * share[j] for j in range(4)) / share.mean()
    return 1 - fail


def boxes(fmt, dev1):
    """The chance that column 0, which carries the offset, and that the other columns stay in the verifier's box."""
    inside = lambda s: 1 - 2 * float(ndtr(-(2 ** 19 - BETAS[fmt.name]) / s))
    return inside(math.hypot(dev1, 41400)) ** 256, inside(dev1) ** (256 * (fmt.l - 1))


RULE, OLD_RULE = (32, 10, 1 / 256), (8, 6, 1 / 16)


# ---- the argument
lb = lambda n, k: (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / LN2
up = lambda a, b: -(-a // b)


@functools.cache
def nodes(q, n, cap=0):
    """The mean count of nodes that open q distinct leaves among n, below a cap of 2^cap nodes."""
    total, size = 0.0, 1
    none = lambda w: 2.0 ** (lb(n - w, q) - lb(n, q)) if n - w >= q else 0.0
    while size < n >> cap:
        total, size = total + n // size * (none(size) - none(2 * size)), 2 * size
    return total


def argument(entries, sent, extra, s, beta, q, eta, log_n, work, other=None, rho=5, lp=5):
    """One polynomial for each combination and a blind column: bytes, log2 of the errors and of their sum, and the shape."""
    n, rows, d = 2 ** log_n, up(entries, s), 3 * s + 2 * lp - 3
    nu = rows + 1 + rho * up(d + 1 - lp, s)
    nc = up(nu, beta)
    d0 = nc + q - 1
    points = lb(d, lp) - sum(log2(P - 2 ** 20 - i) for i in range(lp)) + log2(math.factorial(lp))
    errors = [lb(n, d0 + 2) - eta * log2(P), -rho * log2(P), points - work[0], lb(d0, q) - lb(n, q) - work[1]] + ([other] if other else [])
    parts = dict(test=5.5 * eta * (nc + q), sent=5.5 * sent + extra, polynomial=5.5 * rho * d, points=5.5 * lp * (nu - rho + beta * q),
                 columns=5.5 * q * beta * s, nodes=48 * nodes(q, n) + 48 + 8)
    total = log2(sum(2.0 ** (min(x, 0) + 200) for x in errors + [-255, -s * log2(P)])) - 200
    return sum(parts.values()), errors, total, dict(rows=rows, nu=nu, nc=nc, d0=d0, wide=beta * (s + lp) + eta, parts=parts)


SHORT = -196.4
block = lambda s=17, beta=2, q=21, eta=17, log_n=14, work=(8, 14): argument(817, 470, 27 + 70 * 26 / 8 + 32, s, beta, q, eta, log_n, work, SHORT)
key_block = lambda: argument(1290, 0, 0, 17, 3, 21, 17, 14, (8, 14))
MOST_NODES = 9 * 21 + 11  # 21 nodes on each of nine levels, and 32 - 21 on the next
KEY_PROOF = 26453

# ---- the pool
SLOTS, CAPS = 16384, (176, 192, 24)
KINDS = {"one": (2, 2), "pair": (2, 3), "base": (4, 7), "three": (4, 4), "four": (5, 5), "five": (6, 6)}


def layout(attempts, n, points, link, g=4):
    """Ciphertexts, pairs, squares, openings inside the engine and bytes of links outside it. A link is "mac" (as built),
    "four" (one MAC row for four attempts) or "inside"."""
    last = {"three": 2} if points == 64 else {"five": 2, "four": 1} if link == "inside" else {"five": 3}
    units = {"one": n - 1, "pair": 1, "base": 1, **last}
    c, p = (sum(up(u * attempts, SLOTS) * KINDS[k][j] for k, u in units.items()) for j in (0, 1))
    signs, opened = (n + 7, n + 14) if points == 128 else (n + 6, n + 6)
    if link == "mac":
        return c + 6 * up(2 * attempts, SLOTS), p + 9 * up(2 * attempts, SLOTS), signs * attempts, (opened + 4) * attempts, 24 * attempts
    if link == "four":
        return c + 5 * up(attempts, SLOTS), p + 6 * up(attempts, SLOTS), signs * attempts, opened * attempts + 13 * attempts // 4, 6 * attempts
    return c + up(4 * up(attempts, g), SLOTS), p, signs * attempts, opened * attempts + 4 * up(attempts, g), 0


@functools.cache
def pool(s, attempts, n, points, link, g=4):
    """Bytes sent and received by a party for the coins of a pool, by the count of code/calc/moulin/costs.py."""
    c, p, squares, opened, links = layout(attempts, n, points, link, g)
    costs.EXPECTED["pool"] = c, p
    upload, key, products, first, answer = costs.engine(s, "pool", squares)
    h = costs.HASHED
    last = costs.listed(s, 64 + 32) if link == "inside" else (370 + links, 36 + 372 * s + links)
    return costs.add(costs.listed(s, 128 + 3 * h["toss"]), upload, costs.echo(s, 64), key, products, costs.summed(opened),
                     costs.final_check(s, h, first, answer), last)


fits = lambda attempts, n, points, link, g=4: all(x <= y for x, y in zip(layout(attempts, n, points, link, g), CAPS[:2]))
