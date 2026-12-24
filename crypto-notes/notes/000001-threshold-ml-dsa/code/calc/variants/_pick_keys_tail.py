"""The tail of the key check of the pooled pick on a key on small groups (ideas/test-hidden/glaze-pooled-keys.md), for pick_keys_check.py.
Spectra are in steps of 2^-27. All masses are rounded up, and only positive masses are added."""
from functools import cache
from math import ceil, comb, lcm, log, log2, sqrt

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import gammaincc

from _glaze_groups import key_of

FORMATS = {65: (5, 6, 49, 1183), 87: (7, 8, 60, 941)}      # l, k, tau and the constant of the reserve
LAMS, CELL, LN2 = (0.45, 0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9), 0.004, log(2)


class Row:
    """Widths of key and nonce. var: the variance of a rest in each part; weights: the sum of its squared weights; scale: D."""

    def __init__(s, fmt, T, dev1, dev2, var, weights=0., scale=None, caps=(0.4, 5.4)):
        l, k, s.tau, c = FORMATS[fmt]
        s.dev, s.fmt, s.T, s.caps, s.weights, s.scale, s.shape, s.var = (dev1, dev2), fmt, T, caps, weights, scale, (l, 1, k - 1), np.array([var[0], var[1], var[1]], float)
        s.nonce = np.array([dev1 ** 2 / T, 45000 ** 2 / T - 4092 ** 2 / 12, dev2 ** 2 / T - 4092 ** 2 / 12]) - 256
        s.reserve = ceil(1e4 * max(1200 ** 2 / s.nonce[2], 32 * c * c / s.nonce[0]))
        s.unit = 256 * 2. ** 27 / s.nonce / (1 - s.reserve / 1e4)      # steps at a root for one polynomial of variance 1
        s.mu = float(s.unit * s.var @ s.shape)
        s.v = lambda mean: T * s.tau * mean * 2. ** -27
        s.floor = lambda mean: max(25600 * 8 / s.reserve, 0.031 * mean) + 1

    def eps(s, r, weights=None):
        """The root of what roundings of variance r squared steps add at a root, but for exp(-120), and the rounding to 1 / D."""
        a = s.unit * r * (s.weights if weights is None else weights) / 1024
        if not a.max():
            return 0.
        x = minimize_scalar(lambda th: (120 - sum(n * log(1 - th * y / a.max()) for n, y in zip(s.shape, a))) / th, bounds=(1e-3, 0.999), method="bounded").fun * a.max()
        return sqrt(x) + 163 / 32 / s.scale * sqrt(s.unit @ s.shape)


def grouped(T, N, h, rho, dev1, dev2, caps=(0.4, 5.4)):
    key = key_of(T, N, h); w = key.weights(T); terms = key.terms(T)[1]
    var = [float(sum(n * w[p] ** 2 * key.steps(p[0], x) for p, n, _ in terms)) / 1024 for x in rho]
    row = Row(87, T, dev1, dev2, var, float(sum(n * w[p] ** 2 for p, n, _ in terms)), lcm(*range(1, key.m + 1)), caps)
    row.key, row.rho, row.rests = key, rho, key.m * comb(N - 1, T - 1)
    return row


@cache
def root(shape, scales, top=32.):
    """Masses of a sum of gamma variables of mean 1 on cells, each part at the upper end of its cell, and the mass past top."""
    n = int(top / CELL); e = np.arange(n + 1) * CELL; out = None
    for k, w in zip(shape, scales):
        s = gammaincc(k, e / w); m = np.concatenate([[0], s[:-1] - s[1:], s[-1:]])
        if out is not None:
            c = np.convolve(out, m); m = np.append(c[:n + 1], c[n + 1:].sum())
        out = m
    return e, out[:-1], out[-1]


def spectrum(row, var):
    a = row.unit * var; tot = float(a @ row.shape); e, p, far = root(row.shape, tuple(np.round(a / tot * (1 + 1e-6), 9)))
    return e * tot, p, far


def over(f, p, far, bar, cells=2500):
    """The chance that the mean of 128 independent values f >= 0 with masses p passes bar."""
    if bar <= 0:
        return 1.
    j = np.ceil(f / (128 * bar / cells) - 1e-9).astype(int); big = j > cells
    q, out = np.bincount(j[~big], p[~big], cells + 1), far + p[big].sum()
    for _ in range(7):
        c = np.convolve(q, q); out = min(2 * out + c[cells + 1:].sum(), 1.); q = c[:cells + 1]
    return out


def tests(row, mean, lam):
    """The tests (i), (ii) and (iv) as a function of the target, its least value and a bar on its mean, and the cap of (iii)."""
    dev, top = row.caps
    out = [(lambda t: np.maximum(t, lam * mean), lam * mean, mean - 83), (lambda t: np.maximum(t + 83 - mean, (1 - lam) * mean) ** 2, ((1 - lam) * mean) ** 2, (dev * mean - 9) ** 2)]
    if dev / (1 + sqrt(lam)) > 0.2509:
        low = (1 - sqrt(lam)) * sqrt(mean)
        out.append((lambda t: np.maximum(np.sqrt(t + 83) - sqrt(mean), low) ** 2, low ** 2, (0.2509 - 4 / sqrt(lam) / mean) ** 2 * mean))
    return out, top * mean - 166


def fail(row, mean, eps=None, show=False):
    """log2 of delta: 1.02 times the chance of the event on the normal part of a rest, at the best lambda."""
    e, p, far = spectrum(row, row.var - 1.5 * row.weights / 1024); t = (np.sqrt(e) + (row.eps(1.5) if eps is None else eps)) ** 2; best = (1.,)
    for lam in LAMS:
        sums, cap = tests(row, mean, lam)
        if row.floor(mean) <= lam * mean and 1 - lam < row.caps[0]:
            parts = [over(f(t) - low, p, far, bar - low) for f, low, bar in sums] + [128 * (p[t > cap].sum() + far)]
            best = min(best, (sum(parts), lam, parts))
    return (log2(1.02 * best[0]), best[1], [round(log2(x + 1e-320), 1) for x in best[2]]) if show else log2(1.02 * best[0])


def least(row, bits, low=1.1, high=3.4):
    """The least mean, in steps and a multiple of 8, with delta under 2^-bits."""
    a, b = int(low * row.mu / 8), int(high * row.mu / 8)
    while b - a > 1:
        c = (a + b) // 2; a, b = (a, c) if fail(row, 8 * c) <= -bits else (c, b)
    return 8 * b


def pairs(key):
    """(log2 of a count, a bound on the correlation) for pairs of rests of two honest parties, as in set_counts_late.py, with 0.001 for integer variances."""
    from pathlib import Path
    text = (Path(__file__).resolve().parent / "set_counts_late.py").read_text(); names = {}
    exec("from _group_keys import C, gcd\nfrom math import log2\nimport numpy as np\n" + text[text.index("def classes"):text.index("def exact")], names)
    return [(c, r + 0.001) for c, r in names["classes"](key)[0]]


late_bits = lambda key, bits: brentq(lambda d: np.logaddexp2.reduce([c - min(2 * d / (1 + r), 199) for c, r in pairs(key)]) + bits, 1, 200)
