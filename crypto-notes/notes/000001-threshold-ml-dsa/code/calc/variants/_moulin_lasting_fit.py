"""Tails and the fit of the classes of Moulin on a lasting engine key, in double precision."""
from collections import Counter
from functools import lru_cache
from math import ceil, erfc, exp, floor, log, log2, prod, sqrt

import numpy as np
from scipy import optimize, special, stats

from _moulin_lasting import *

CHAIN = [1, 6]
while len(CHAIN) < 60:
    CHAIN.append(7 * CHAIN[-1] - CHAIN[-2])
width = lambda c: 13.2 * sqrt(sum(float(a) ** 2 for a in CHAIN[:c[0]]) + float(c[1]) ** 2)
LN2, T_LONG = log(2), 14.24


def short(x, keep=7, down=False):
    """x rounded to keep bits, up unless down is set, as one number."""
    e = floor(log2(x)) - keep + 1
    a = floor(x / 2**e) if down else ceil(x / 2**e)
    while a % 2 == 0:
        a, e = a // 2, e + 1
    return a * 2**e


def chain(w):
    m = next(m for m in range(2, 59) if (w / 13.2) ** 2 <= sum(float(a) ** 2 for a in CHAIN[:m + 1]))
    return m, min(CHAIN[m], short(sqrt((w / 13.2) ** 2 - sum(float(a) ** 2 for a in CHAIN[:m]))))


def over(k, nats):
    """The least d with k (d - ln(1 + d)) / 2 >= nats."""
    return optimize.brentq(lambda d: k * (d - np.log1p(d)) / 2 - nats, 0, 1e4)


gram = lambda n: (1 + over(n, 256 * log(41) + 138 * LN2)) / 2 * 10 / 9


def moment(a, M):
    """E exp(a E^2) on E <= M, plus the chance of E > M, for E exponential of mean 1."""
    z = 1 / (2 * sqrt(a))
    return (special.dawsn(z) + exp(a * M * M - M) * special.dawsn(sqrt(a) * M - z)) / sqrt(a) + exp(-M)


def tail(weights, v):
    """ln of a bound on the chance that sum c E^2 passes v, with the best cut M and parameter; weights maps c to a count."""
    count, top, best = sum(weights.values()), max(weights), (0.0, 1, 0)
    for M in range(8, 131, 2):
        f = lambda x: -exp(x) * v + sum(k * log(moment(exp(x) * c, M)) for c, k in weights.items())
        r = optimize.minimize_scalar(f, bounds=(-16, log(1.3 / (top * M))), method="bounded")
        best = min(best, (np.logaddexp(log(count) - M, r.fun), M, exp(r.x)))
    return best


@lru_cache(None)
def shells(kind):
    """Thresholds v_i with the bound on the chance of passing each, for the read pairs of a layout or for the probe."""
    weights = {1.0: 256} if kind == "probe" else {d / 2: 128 * k for d, k in Counter(int(x) for x in counts(kind)["degree"]).items() if d}
    v, out = 2 * sum(c * k for c, k in weights.items()), []
    while not out or out[-1][1][0] > -141 * LN2:
        v = ceil(v * (1.25 if kind == "probe" else 1.02))
        out.append((v, tail(weights, v)))
    return weights, out


@lru_cache(None)
def margin(kind):
    """The margin over s^2, for noise of width s, at a chance of 2^-139."""
    claims, half = (ROWS, 1) if kind == "probe" else (CLAIMS, 2)
    s = shells(kind)[1]
    f = lambda x: np.logaddexp.reduce([p + log(2 * claims) - x * x / (half * 512 * v) for p, (v, _) in zip([0] + [y[1][0] for y in s], s)] + [s[-1][1][0]]) + 139.02 * LN2
    return optimize.brentq(f, 100, 1e7)


def passes(s, h, dev, bound, grid=4096):
    """The chance that a sum of s uniform values on [-h, h] and a normal one lies beyond the bound."""
    if s * h + 7 * dev <= bound:
        return 0.0
    span = 2 * (s * h + 9 * dev)
    t = 2 * np.pi * np.arange(1, grid) / span
    cf = np.sinc(t * h / np.pi) ** s * np.exp(-(t * dev) ** 2 / 2)
    return max(0.0, 1 - 2 * bound / span - (2 / np.pi) * float(np.sum(cf * np.sin(t * bound) / np.arange(1, grid))))


some = lambda p, count: 1 - (1 - min(p, 1)) ** count           # one of so many independent tests fails


@lru_cache(None)
def long_sum(s, edge):
    """The chance that the variance test fails at some party of s, where edge is the bound over the variance of an entry. Given the length of the whole sum, the tests of the parties count as independent."""
    x = np.arange(120, 520, 0.5)
    return float(np.sum(stats.chi2.pdf(x, ROWS) * (1 - (1 - stats.ncx2.sf(s * edge, ROWS, (s - 1) * x)) ** s)) * 0.5)


def failures(r, s, kind):
    """The chance that a test fails at some honest party of s signers, for normal values: four tests, some of them on lanes and on the probe."""
    c = counts(kind)
    n, ph = D * c["samples"], width(r["nz"]) ** 2 + 4.0 ** r["cut"] / 12
    k1 = some(erfc((r["br"] / (n * 4.0 ** r["cut"] / 12) - 1) * sqrt(n) / 0.8945 / sqrt(2)) / 2, s)
    row = width(r["y"]) ** 2 + n * ph / 2
    k3 = long_sum(s, r["bz"] / row)
    mixed = s * ph * sqrt(2 * D * D * len(c["read"]) / 2)
    k7 = some(passes(s, r["h"] - r["mu"], sqrt(s * width(r["lg"]) ** 2 + mixed**2), r["bL"]), CLAIMS)
    v = s * (r["h2"] ** 2 / 3 + width(r["lg2"]) ** 2)
    k7p = stats.chi2.sf(25 * (r["Q"] / 4) ** 2 / v, ROWS)
    return dict(K1=k1, K3=k3, K6=some(r["mu"] / r["h"], s * CLAIMS), K6p=some(r["mu2"] / r["h2"], s * ROWS), K7=k7, K7p=k7p)


def fails(r, s, kind):
    """The chance that an honest session ends at one of these tests."""
    return 1 - prod(1 - x for x in failures(r, s, kind).values())


def fit(kinds, top, s0=3.925, w=132):
    """The class for these layouts and up to top signers with the fewest bytes at top signers, failures counted. For w above 132 the three shared masks grow with the root of Q."""
    q, grow = float(Q if w == 132 else 2**w), 2 ** ((w - 132) / 2)
    shared = dict(SHARED, **{k: chain(width(SHARED[k]) * grow) for k in ("pm", "lg", "lg2")}) if w != 132 else SHARED
    cs = [counts(k) for k in kinds]
    n, pairs = D * max(c["samples"] for c in cs), max(c["pairs"] for c in cs)
    other = D * pairs * log2(top) + 44 * max(c["opened"] + c["openings"] for c in cs)
    g, mu0, mu1 = ceil(gram(n) * 200) / 200, max(margin(k) for k in kinds), margin("probe")
    chi, tn, best = stats.chi2.isf(1e-4, ROWS), 1 + over(n, 138 * LN2), None
    pm, lg, lg2 = (width(shared[k]) for k in ("pm", "lg", "lg2"))
    for cut in range(44, 58):
        for sig in np.arange(s0 + 0.02, 6.5, 0.02):
            nz, res = chain(sig * P), 4.0**cut / 12
            s, br = width(nz), short(n * res * (1 + 5 / sqrt(n)), 10)
            room, X0, R = 1 / s0**2 - (P / s) ** 2, 0.0, sqrt(br)
            for _ in range(8):
                left = room - P * P * (512 * X0**2 / pm**2 + CLAIMS * (181.02 * shared["B"] * (X0 + R) + sqrt(n) * P / 2) ** 2 / lg**2 + 2**26 * (X0 + R) ** 2 / lg2**2) * 1.03
                if left <= 0:
                    break
                y = chain(P * sqrt(g * n / left))
                bz = short(chi * (width(y) ** 2 + n * (s * s + res) / 2))
                X0 = max(X0, sqrt((top - 1) * bz) / 5)
            if left <= 0:
                continue
            bn = short(sqrt(tn * n) * s * 1.0001, 9)
            F = X0 + R + bn
            bL = (q / 2 - T_LONG * sqrt(128) * F * F - sqrt(n) * P * F / 2) * 0.9995
            if bL <= 4.6 * sqrt(top) * lg or sqrt(128) * F * F > 0.098 * q:
                continue
            f = top * CLAIMS * mu0 * s * s / sqrt(3 * ((bL / sqrt(top) / 4.4) ** 2 - lg * lg))
            if f < 0.6:
                best = min(best or (1e99,), (((w - cut) * n + other) / (1 - f), cut, nz, y, br, bz, bn, short(bL, down=True)))
    if best is None:
        return None
    r = dict(shared, **dict(zip(("cut", "nz", "y", "br", "bz", "bn", "bL"), best[1:])), Q=Q if w == 132 else 2**w, w=w, top=top, samples=n // D, pairs=pairs, g=g)
    s = width(r["nz"])
    r["mu"], r["mu2"] = short(mu0 * s * s * 1.0001), short(mu1 * s * s * 1.0001)
    pick = lambda key, lo, hi: min((short(x, 5) for x in np.geomspace(lo, hi, 90)), key=lambda x: fails(dict(r, **{key: x}), top, kinds[-1]))
    r["h2"] = q / 64
    r["h"] = pick("h", r["bL"] / top, r["bL"] / 2)
    r["h2"] = pick("h2", q / 80, q / 16)
    return r
