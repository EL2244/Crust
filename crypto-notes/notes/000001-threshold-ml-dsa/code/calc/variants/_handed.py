"""The model behind ideas/test-hidden/handed-nonces.md: shells, level, circle, coin, moduli and sizes."""
from functools import lru_cache
from math import ceil, comb, exp, expm1, floor, log, log2, sqrt

import numpy as np
from mpmath import mp, mpf
from scipy.special import betainc, log_ndtr, ndtr
from sympy import nextprime, prevprime

from _pingo import GAUSS, HINTS, PS, STOCK, TAILS, _centred, _fit, bits, cap, rest, z_rate

STEP, NU, G, LOG_Q, CUT, EDGE = log(2) / 256, 43, 128, 65, 2.0**-86, 2.0**-14
VARPI, FINE, CHANCE, LD = 2**14 / STEP, STEP / 16, -np.diff(np.array(TAILS + (0,))), np.longdouble
DIGITS, DROP = ((4, 27), (5, 32), (5, 37)), 2.0**-12.9      # the low digits of Frazil's coin at G = 128; the level less the level of the lack
FINER = ((4, 29), (4, 33), (4, 37), (4, 41))                # the low digits on a circle of 2^24 points
gap = lambda f: 0.29 if f > 1 else 0.1                      # the second case of the lemma on one attempt begins this far under the level
C1 = lambda f: 1.54 if f > 1 else 4.9                       # c_1 of the lemma on one attempt


@lru_cache(None)
def shells(sigma):
    """Q_0, ..., Q_15: the least integers that the squared norm passes with at most the tail chance, from its exact masses under a tilt."""
    size, x, out = 1 << 19, np.arange(0, 400), []
    norm = log(2 * np.exp(-x[1:]**2 / (2 * sigma**2)).sum() + 1)
    for tail in CUT + (1 - CUT) * np.array(TAILS[1:] + (0,)):
        wide = 1 + 1.35 * sqrt(-log(tail) / 128) if tail < 0.01 else 1.0      # the tilted variance over the plain one
        one = np.zeros(size)
        one[x * x] = np.where(x > 0, 2, 1) * np.exp(-x**2 / (2 * sigma**2 * wide))
        z = one.sum()
        mass = np.maximum(np.fft.irfft(np.fft.rfft(one / z)**256, size), 0)
        t, n = (1 - 1 / wide) / (2 * sigma**2), np.arange(size)
        centre = 256 * sigma**2 * wide
        above = np.cumsum((mass * np.exp(-t * (n - centre)))[::-1])[::-1]      # the masses from n on, less a common factor
        out.append(int(np.argmax(np.log(np.maximum(above, 1e-300)) + 256 * (log(z) - norm) - t * centre <= log(tail))) - 1)
    return tuple(out)


@lru_cache(None)
def extremes(b, most, sigma, dim=256):
    """For each sign and 0 to 'most' cheaters: (least value, masses) of sign times their extreme total, in the unit FINE."""
    ends, out, wide, slack = np.sqrt(shells(sigma)) / sigma, {}, b * (1 + 2**-13.9), 0.00018 * b
    for sign, base, least in ((1, slack - b * b / 2, 1.001 * b), (-1, slack + 0.501 * b * b, 0)):
        m = np.arange(ceil((base + wide * least) / FINE), ceil((base + ends[-1] * wide) / FINE) + 1)
        y = (m * FINE - base) / wide
        tail = sum(p * betainc((dim - 1) / 2, 0.5, np.clip(1 - (y / q)**2, 0, 1)) / 2 for p, q in zip(CHANCE, ends))
        one, total = np.append(1 - tail[0], -np.diff(tail)), (0, np.ones(1))
        for c in range(most + 1):
            out[sign, c] = total
            total = (total[0] + m[0], np.convolve(total[1], one))
    return out


def over(y, v):
    """E(exp(y + theta) - 1)+ for theta normal with variance v and mean -v/2."""
    a, c = y + log_ndtr((y + v / 2) / sqrt(v)), log_ndtr((y - v / 2) / sqrt(v))
    return np.exp(c) * np.expm1(a - c)


def lack(n, cheats, b, sigma, level, above, eps, under):
    """(2^65 (Z - 1), t) at this level, with the end of the range 'above' nats over it."""
    best = None
    for t in (0.005, 0.01, 0.02, 0.04, 0.08):
        z = 0
        for c in range(cheats + 1):
            (start, m), v = extremes(b, cheats, sigma)[1, c], (n - c) * b * b * (1 + sigma**-2) * (1 + 2.0**-32)
            x = (start + np.arange(len(m))) * FINE - level
            d = (1 + 2.0**-10) * (over(x + DROP, v) + over(x - above + 2.0**-30 + t, v) / expm1(t)) + 3 * eps * np.exp(x) * (x > -under)
            z = max(z, float(m @ d))
        best = min(best or (np.inf,), (2.0**LOG_Q * (1 + 1e-5) * z, t))
    return best


def below(n, cheats, b, sigma, far):
    """log2 of the chance that the total lies under -far."""
    out = []
    for c in range(cheats + 1):
        (start, m), v = extremes(b, cheats, sigma)[-1, c], (n - c) * b * b * (1 + sigma**-2) * (1 + 2.0**-32)
        out.append(float(m @ ndtr(((start + np.arange(len(m))) * FINE - far + 2.0**-30 + v / 2) / sqrt(v))))
    return log2(max(max(out), 1e-300))


def least(good, lo, hi):
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if good(mid) else (mid, hi)
    return hi


margin = lambda L, n0: L * (10.9 * sqrt(n0) * 2.0**-22 + 2.0**-40 + 2.0**-70)      # eta, with the step of the grid and 1 / P
passes = lambda level, L, n0: exp(-level - margin(L, n0)) * -expm1(-L / G) * G / L


@lru_cache(None)
def geometry(n, f, b, sigma, n0):
    """(level, circle, k0) with the best pass: 2^65 (Z - 1) <= 0.27, and the far end under 2^-160."""
    cheats, unit, best = min(f, n - 1), b * sqrt(n), None
    far = least(lambda x: below(n, cheats, b, sigma, x / 1000) <= -160, int(12000 * unit), int(19000 * unit)) / 1000
    for k0 in (3, 4, 5, 6):
        L = 26 * unit
        eps = 1.3 * errors(n, b, L, k0)
        for _ in range(3):
            level = least(lambda x: lack(n, cheats, b, sigma, x / 1000, k0 * L / G - EDGE, eps, gap(f))[0] <= 0.27, int(8000 * unit), int(11000 * unit)) / 1000
            L = ceil(1000 * (far + level + EDGE) / ((G - 2 - k0) / G - 2 * 10.9 * sqrt(n0) * 2.0**-22)) / 1000 + 0.002
        best = max(best or (0,), (passes(level, L, n0), level, L, k0))
    return best[1:]


@lru_cache(None)
def measure(n, f, b, sigma, n0, level, L, k0):
    """2^65 (Z - 1), t, eps_1 and log2 of the far end at this level, circle and k0."""
    cheats, eps = min(f, n - 1), errors(n, b, L, k0)
    z, t = lack(n, cheats, b, sigma, level, k0 * L / G - EDGE, eps, gap(f))
    return dict(z=z, t=t, eps=eps, low=below(n, cheats, b, sigma, (G - 2 - k0) * L / G - level - 2 * margin(L, n0) - EDGE))


top_bits = lambda L: 44 + max(0, ceil((L - 1.5) / log(2)))      # compared bits of the top table of the coin
more_bits = lambda L: max(0, ceil(log2(L / 1.5)))               # further compared bits in each low digit


@lru_cache(None)
def coin(L, k0, top=None, less=0, ring=22):
    """The largest relative error of Pr[E >= y], as in moulin_tables_constants.py, with 'top' compared bits in the top table."""
    mp.prec = 300
    digits = DIGITS if ring == 22 else FINER
    low, most, u, ld = ring - 7, G - 1 - k0, mpf(L) / 2**ring, lambda x: LD(float(x)) + LD(float(x - mpf(float(x))))

    def masses(x, n):
        m = [int(v / sum(x) * 2**n + mpf(1) / 2) for v in x]
        return [2**n - sum(m[1:])] + m[1:]
    at = low - sum(w for w, _ in digits)
    t = (LD(2**at) - np.arange(2**at, dtype=LD)) / LD(2**at)
    for w, n in digits:
        m = masses([mp.exp(-u * 2**at * j) for j in range(2**w)], n + more_bits(L) - less + w)
        t, at = np.concatenate([(LD(sum(m[j + 1:])) + LD(m[j]) * t) / LD(sum(m)) for j in range(2**w)]), at + w
    r = mp.exp(-u * 2**low)
    high, rise = masses([r**j * (1 - r) for j in range(most)] + [r**most], (top or top_bits(L)) + 2 * (ring - 22) - less + 7), np.exp(np.arange(len(t), dtype=LD) * ld(u))
    return max([float(abs((LD(sum(high[j + 1:])) + LD(high[j]) * t) / LD(sum(high)) * rise * ld(r**-j) - 1).max()) for j in range(most)]
               + [abs(float(high[most] / mpf(sum(high)) / r**most - 1))])


def first_share(one, two, rests, fail=0.005):
    """rho_1: the share of the first part in Gamma that all roots of all rests stay under but for 'fail'. one, two: the mean of one polynomial's term."""
    tail = lambda r: betainc(6, 5, 1 - r * two / (r * two + (1 - r) * one))
    return least(lambda x: 128 * rests * tail(x / 100) <= fail, 0, 100) / 100


def moduli(v1, rho1, points):
    """(p1, p2): the largest prime that the width allows, and the least prime beside it."""
    p1 = prevprime(int(sqrt((1 - rho1) * v1 - 1) / 1.75) + 1)
    p2 = nextprime(max(2**20 // p1, points))
    return prevprime(2**20 // p2 + 200) if p2 * p1 > 1.2 * 2**20 and p2 * prevprime(2**20 // p2 + 200) > 2**20 else p1, p2


def widths(n, m, key, rests, centred, cell):
    """Rows (B, format passes, V1, omega, one, two, deviations) on a grid of widths, less those that another row beats."""
    r, tail, out = ceil(4.0**(23 - cell) / 12), 0.02 / rests, []
    if centred:
        grid = [(b, c, x, y, z) for b, c, x, y, z in _centred.pads(n, m, key, lambda x: cap(x, tail), r, 1.002, _fit.MARGIN) if c > 0.6]
    else:
        grid = [(None, None, x, y, y) for x in range(95000, 125001, 2500) for y in range(18500, 25001, 250)]
    for b, c, x, y, z in grid:
        v1, v2, v0 = x * x // n, y * y // n - r, z * z // n - r
        if v2 < 2 * 1200**2:
            continue
        one, two, w2 = key[0]**2 / v1, key[1]**2 * (5 / v2 + 1 / v0) / 6, max(1200**2 / v2, 32 * 1183**2 / v1)
        if b is None:
            b = sqrt(49 * m * cap(5 * one / (5 * one + 6 * two), tail) * 256 * (5 * one + 6 * two) * 1.002 / (1 - w2))
            c = HINTS(y) * z_rate(PS, x) - _fit.MARGIN
        out.append((ceil(b * 1e4) / 1e4, c, v1, sqrt(w2), one, two * (5 / 6 if centred else 1), (int(x), int(y), int(z))))
    return [x for x in out if not any(y[0] <= x[0] and y[1] > x[1] + 1e-9 for y in out)]


latent = lambda omega: max(14.0, ceil(14 / omega) / 10)      # the aim for sigma_a


def scales(L, aim):
    """(g2, sigma_a, P, the circle that these give)."""
    mp.prec = 300
    varpi = mpf(2)**22 / mp.log(2)
    g2 = int(mp.ceil(aim * 2**(NU - 1) / varpi))
    P = nextprime(int(mp.ceil(L * 2 * g2 * varpi**2)))
    while P % 4 != 1:      # then X^4 - g is irreducible for a non-square g
        P = nextprime(P)
    return g2, float(g2 * varpi / 2**(NU - 1)), P, float(P / (2 * g2 * varpi**2))


ONCE = ((14, 128), (34, 128), (64, 2), (33, 2), (34, 2))                    # entries of a pool: kappa, H, roots of (K2) and (K3)
EACH = ((31, 1), (4, 256), (0, 16), (6, 3), (31, 1), (16, 3))               # entries of an attempt
size = lambda entries, N, f: sum(k * bits(m, N, f, 43) for m, k in entries) / 8
levels = lambda K, once=True: ceil(log2(once * (128 + 128 + 4) + K * (256 + 3 + 16 + 1 + 4) + 1))      # levels of the folding


def errors(n, b, L, k0, ring=22, nu=NU):
    """eps_1: the coin, the hidden rounding of the mask, the ripple of the lattice and the rotation."""
    return coin(L, k0, ring=ring) + 1.01 * (L / 2**ring)**2 / 8 + n * (2.0**-46.4 + 1.02 * b * b * 2.0**(8 - nu))


def sums(b, sigma):
    """The sums of D^2 / 4^m that honest entries can reach: an attempt apart from a, and a pool."""
    Q, top = shells(sigma), (VARPI * b)**2
    widest = max([Q[0]] + [y - x + 1 for x, y in zip(Q, Q[1:])])
    roots = lambda x: x / 4.0**64 + 2 * sqrt(x) / 4.0**33 + 8 * sqrt(x) / 4.0**34      # Rest: y1^2 <= x, y2^2 <= 2 y1, z <= 2 y2
    square = max((top / 49)**2, (100 * top)**2 / (2 * 4476**2)) / 4.0**34              # H: the sum is convex in H_0, so largest at an end
    return 3 + 3 + 3.47 + (4 * widest + 1) / 4**6, top / 49 / 4**14 + square + roots(2.0**88 * top) + roots(2.0**36 * 1e4 * top**2)


def loss(g, n, f, sigma, eta=1.0):
    """(bits lost at 2^-192 with all statistical terms at zero, log2 c0, the bits for the tilt and for eps_1), by the printed theorem."""
    q, room = 2.0**LOG_Q, 192 * log(2) - log(eta)
    c0 = 0.51 / 7.988 * 4.0**-43 * n * ((sigma**2 + 12 + shells(sigma)[0] / 1024) * q + 53 * 2.0**62 + 2**20)
    term = min(C1(f) * q * x * g["eps"]**2 + room / x for x in np.geomspace(2, 2**20, 2000))
    core = 2.0**-66 + (1 - 2.0**-14) * (g["z"] + n * q * (2.0**-85.9 + 2.0**-75) + (2 * n + 2) * q * 2.0**-109 + term - room)
    return min(x * c0 + 2.0**-8 + (1 - 1 / x) * core for x in np.geomspace(2, 2**12, 2000)) / log(2) + 192, log2(c0), g["z"] / log(2), term / log(2)


ramp = lambda a, n, f: 1.01 * rest(a, a, n, f, range(1, n - f) if a == f + 1 else [s for s in (2, 3) if s < n - a + 1])
