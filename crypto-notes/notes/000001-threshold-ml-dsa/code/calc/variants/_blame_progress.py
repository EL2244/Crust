"""An estimate of the blocks that cheaters cost in proofs/pingo-robust.md (no theorem states it), by quadrature and convolution, each rounded to its safe side."""
from functools import lru_cache
from math import ceil, exp, expm1, log, log1p, sqrt

import numpy as np
from scipy.signal import fftconvolve
from scipy.special import betainc
from scipy.stats import chi

from _audit import ROWS
from _pingo import CUT, POOL, STEP, TAILS, WINDOW, margin

TOP, GRID, SMALL, AHEAD, CAP = 1 + 2.0**-10, 1e-4, 1e-4, 20, 1.1  # the largest entries, nats, what x-bar adds, blocks, nats
TAIL = np.array(TAILS + (0.0,))
CHANCE, ENDS = -np.diff(TAIL), np.append(chi.ppf(CUT, 257), chi.isf(CUT + (1 - 2 * CUT) * TAIL[1:], 257))
F = lambda s: -expm1(-s) / s


def calm(t, n):
    """The chance that an attempt passes, from the ends of the window."""
    top = ROWS[t, n][1]
    return exp(-STEP * ceil(top / STEP)) - exp(-STEP * ceil((top + WINDOW) / STEP))


@lru_cache(None)
def one(b, sign):
    """Cells of the grid, by their lower ends, and the masses of one cheater's lowest (-1) or highest (1) product of radius and cosine, times b."""
    y = np.arange(-ceil(ENDS[-1] * b / GRID) - 1, ceil(ENDS[-1] * b / GRID) + 2) * GRID
    mass = 0
    for p, low, high in zip(CHANCE, ENDS[:-1], ENDS[1:]):
        x = np.clip(y / (b * np.where(y * sign > 0, high, low)), -1, 1)
        above = betainc(128, 0.5, 1 - x * x) / 2  # the chance that a cosine passes |x|
        mass = mass + p * np.where(y[:-1] >= 0, above[:-1] - above[1:], above[1:] - above[:-1])
    return y[:-1], mass


@lru_cache(None)
def total(b, sign, count, up):
    """Places and masses of the sum over 'count' cheaters at the largest entries, each read at the upper or lower end of its cell."""
    y, m = one(b, sign)
    out = np.array([1.0])
    for _ in range(count):
        out = np.maximum(fftconvolve(out, m), 0)
    return TOP * ((y[0] + up * GRID) * count + GRID * np.arange(len(out))), out


def power(places, mass, count, step):
    """The masses of a sum of 'count' copies, on multiples of step, each copy rounded up."""
    k = np.ceil(places / step).astype(int)
    low, out = k.min(), np.array([1.0])
    single = np.bincount(k - low, mass)
    for _ in range(count):
        out = np.maximum(fftconvolve(out, single), 0)
    return (low * count + np.arange(len(out))) * step, out


def over(places, mass, edge):
    """The least mean of (x - s)+ / (edge - s) over s, a convex bound on the chance that x passes the edge."""
    above, first = np.cumsum(mass[::-1])[::-1], np.cumsum((mass * places)[::-1])[::-1]
    s = places < edge
    return float(((first - places * above)[s] / (edge - places[s])).min())


@lru_cache(None)
def scores(t, n):
    """What the figures read of f cheaters' scores."""
    f, b, p = (n - 1) // 3, ROWS[t, n][0], calm(t, n)
    low, high = p * exp(-f * (margin(b) + b * b / 2)), p * exp(f * (margin(b) - b * b / 2))
    h = lambda sign, nu, up: float(one(b, sign)[1] @ np.exp(nu * (one(b, sign)[0] + up * GRID)))
    least = min(h(-1, nu, 0) for nu in np.linspace(0, TOP, 401)) - 1e-8
    spread = lambda sign, c: c * c * max(1, h(sign, TOP, 1))**(2 * f) * ((h(sign, 2 * TOP, 1) / h(sign, TOP, 0)**2)**f - 1)
    y, m = total(b, 1, f, 1)
    return dict(f=f, b=b, p=p, low=low, high=high, q0=low * least**f, mean=(low * max(1, h(-1, TOP, 1))**f, high * h(1, TOP, 1)**f),
                square=(low**2 * max(1, h(-1, 2 * TOP, 1))**f, high**2 * h(1, 2 * TOP, 1)**f), var=(spread(-1, low), spread(1, high)),
                up=(high * np.exp(y), m), capped=float(m[y + log(high / p) > CAP].sum()),
                downs=[(low * np.exp(total(b, -1, i, 1)[0]), total(b, -1, i, 1)[1]) for i in range(f + 1)])


def top(t, n, chance):
    """(q2, its level): the part of the mean of p+ from its top of this mass, as the least of level * chance + E(p+ - level)+."""
    x, m = scores(t, n)["up"]
    k = min(np.searchsorted(-np.cumsum(m[::-1])[::-1], -chance), len(x) - 1)
    return x[k] * chance + float(m @ np.maximum(x - x[k], 0)), x[k]


@lru_cache(None)
def sums(t, n, K):
    """Over K - 1 attempts: the sum of p+ / (1 - p+), and minus the sum of the tangents of p- at its mean exponent."""
    s = scores(t, n)
    (x, m), edge = s["up"], s["p"] * exp(CAP)
    odds = np.where(x < edge, x / (1 - np.minimum(x, edge)), edge / (1 - edge) + (x - edge) / (1 - edge)**2)
    keep = m > 1e-18
    y, w = total(s["b"], -1, s["f"], 0)
    mid = float(w @ y)
    return power(odds[keep], m[keep], K - 1, 1e-4), power(-s["low"] * exp(mid) * (1 + y - mid), w, K - 1, 1e-4)


def tail(v, c, y):
    """A bound on the chance that the largest partial sum passes y, for variance v and terms of at most c: Marshall's, or Bennett's."""
    u = c * y / v
    return np.minimum(v / (v + y * y), np.exp(-v / c**2 * ((1 + u) * np.log1p(u) - u)))


def lucky(v, c, blocks):
    """The function a -> E(Z1 + Z2 - a)+ for the tails of the last blocks of a pool and of the next pool."""
    y = np.arange(0, 60, 0.01)
    z = np.convolve(*(np.append(0, -np.diff(tail(count * v, c, y))) for count in (AHEAD, blocks)))
    x = 0.01 * np.arange(len(z))
    return lambda a: float(z @ np.maximum(x - a, 0))


def theorem(t, n, K, miss, step, audit, score, cuts):
    """The figures for blocks of K attempts, at the cuts M0, M1, S0, S1 and a."""
    s, (m0, m1, s0, s1, a) = scores(t, n), cuts
    f, p, q0, (q2, level), (odds, tangents) = s["f"], s["p"], s["q0"], top(t, n, miss), sums(t, n, K)
    c0, c1, (x, m) = p * exp(m0), p * exp(m1), s["up"]
    q3 = [max(float(w @ np.maximum(y - c0, 0)**e) for y, w in s["downs"]) for e in (1, 2)]
    q4 = [float(m @ np.maximum(x - c1, 0)**e) for e in (1, 2)]
    q5, q6 = over(*odds, s1), over(*tangents, -s0)
    x1 = lambda k: (1 - q0)**k + (1 - (1 - q0)**k) * q2 / q0 + k * (q3[0] + s["mean"][0] * q5 + s["mean"][1] * q6) + K * F(s0) * q4[0]
    above = float(m @ np.maximum(x - level, 0)**2)
    u = (np.arange(200) + 0.5) / 200
    norm = lambda u, k: ((1 - u * q0)**2 + u * u * s["var"][0])**(k / 2)

    def deviation(k):
        b1 = norm(1, k - 1) + (k - 1) * (level * miss + sqrt(above)) * ((u + 1 / 400) * norm(u - 1 / 400, k - 2)).mean()
        b2 = norm(u - 1 / 400, k - 1).mean()
        return (sqrt(k * (b1**2 * s["var"][0] + b2**2 * min(s["var"][1], above))) + sqrt(k * q3[1]) + F(s0) * sqrt(K * q4[1])
                + k * (sqrt(s["square"][0] * q5) + sqrt(s["square"][1] * q6)) + sqrt(SMALL))
    mix = lambda g: (1 - audit) * g(K) + audit * g(K - 1)
    base, d, blocks = mix(x1) + SMALL, mix(deviation), POOL // K
    e = lucky(d * d, base, blocks)(a)
    a1, a2, strike = K * c0 * expm1(s1) / (s1 * score), K * c1 * F(s0) / audit, K * level * F(s0) * step / audit
    return dict(x0=mix(lambda k: (1 - q0)**k), xbar=base + e / blocks + 8 * f / 1024 * audit * strike, base=base, q2=q2 / p, level=level / p, q3=q3[0] / p,
                q4=q4[0] / p, q5=q5, q6=q6, d=d, e=e, a0=a + 2 * e, a1=a1, a2=a2, L=6 + a + 2 * e + max(a1, a2), strike=strike)


def best(t, n, K, miss, step, audit, score, messages=1000):
    """Cuts on a coarse grid, by turns, that make the bound on the blocks for this many messages small."""
    f, s = (n - 1) // 3, scores(t, n)
    cost = lambda c: (lambda r: (messages + f * (r["L"] + 8 * r["strike"])) / max(1 - r["xbar"], 1e-9))(theorem(t, n, K, miss, step, audit, score, c))
    mean = (K - 1) * s["q0"]
    cuts, sizes = [0.2, 0.2, round(0.8 * mean, 2), round(1.6 * mean + 0.2, 2), 5.0], (0.02, 0.02, 0.02, 0.02, 0.25)
    for _ in range(4):
        for i, size in enumerate(sizes):
            for way in (1, -1):
                while cost(cuts[:i] + [round(cuts[i] + way * size, 2)] + cuts[i + 1:]) < cost(cuts):
                    cuts[i] = round(cuts[i] + way * size, 2)
    return cuts
