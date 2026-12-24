"""The draws of one party: section 6 of specs/glaze.md with the changes of C3 and J3, the trials of J5 and the rotation.
The text leaves the order of these bytes to the build, and this file follows the crate in it. Reals have 96 bits after the point."""
import os
import sys
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import exp, isqrt
from types import SimpleNamespace

import mpmath as mp
import numpy as np
from scipy.special import gammainccinv, gammaincinv, ndtri

NOTE = os.path.dirname(os.path.abspath(__file__)) + "/../../../.."
sys.path += [NOTE + "/specs/reference", NOTE + "/code/rime/reference"]
import glaze_joined as J
from core import ladder, sample_from
from glaze_joined import C, le, need, num, q

mp.mp.prec = 330
fixed = lambda x, bits=96: int(mp.floor(x * 2**bits + mp.mpf(1) / 2))
obj = lambda x: np.array([int(v) for v in x], object)


def series(g, terms=22):
    """The tail of the normal law near g, as a polynomial in the step, with 256 bits."""
    he, out = [mp.mpf(1), g], [mp.erfc(g / mp.sqrt(2)) / 2]
    for n in range(terms):
        out.append(-mp.npdf(g) * (-1) ** n * he[n] / mp.factorial(n + 1))
        he.append(g * he[-1] - (n + 1) * he[-2])
    return [fixed(x, 256) for x in out[::-1]]


TAIL = lru_cache(None)(lambda k: series(mp.mpf(k) / 32))
mass = [mp.exp(-mp.mpf(v * v) / 512) for v in range(700)]
SUMS = list(np.cumsum(obj(mp.floor(2**128 * mass[abs(v)] / (2 * sum(mass) - 1)) for v in range(-224, 225))))
LEVELS = [Fraction(1, 2**78)] + [Fraction(k, 32) for k in range(1, 32)] + [Fraction(992 + k, 1024) for k in range(1, 32)] + [1 - Fraction(1, 2**78)]


def normal(d):
    while (x := num(d.read(24))) % 2**191 < 2**96:
        pass
    tail = x % 2**191 + 1
    z = round(-ndtri(tail / 2**192) * 2**52)  # a first value, and then one step of Newton's method
    k, total = (z + 2**46) >> 47, 0
    for c in TAIL(k):
        total = c + (total * (z - (k << 47)) >> 52)
    size = (z << 44) + round((total - (tail << 64)) / 2**160 * 2.5066282746310002 * exp((z / 2**52) ** 2 / 2))
    return -size if x >> 191 else size


def near(d, base, f):
    """Step 5: the discrete Gaussian of deviation 16 around base + f."""
    need(abs(f) < 0.5 - 2**-44, "a centre too near a tie for these floats")
    while True:
        b = d.read(24)
        v = bisect_right(SUMS, num(b[:8]) << 64 | num(b[8:16])) - 224
        gap = exp((2 * v * f - f * f - 224) / 512) * 2.0**64 - num(b[16:])
        need(abs(gap) > 2**20, "a try too near its chance for these floats")
        if v <= 224 and gap > 0:
            return base + v


@lru_cache(4096)
def fix(ctx, seed, a):
    d = J.H("fix", ctx, seed, le(a, 8))
    z = obj(normal(d) for _ in range(257))
    direction = (z << 96) // isqrt(z.dot(z))
    return direction, ((direction + 2**83) >> 84).astype(np.int64), d.u64() % 32, d.u64() % 32


def radius(d, j, j2, shifts):
    shell = (j + shifts[0]) % 32
    shell += (j2 + shifts[1]) % 32 * (shell == 31)
    p = LEVELS[shell] + Fraction(d.u64() << 64 | d.u64(), 2**128) * (LEVELS[shell + 1] - LEVELS[shell])
    low, a = p < Fraction(1, 2), mp.mpf(257) / 2
    p = p if low else 1 - p
    t = mp.mpf((gammaincinv if low else gammainccinv)(128.5, float(p)))
    with mp.workprec(200):
        for _ in range(2):
            off = mp.gammainc(a, *((0, t) if low else (t, mp.inf)), regularized=True) - mp.mpf(p.numerator) / p.denominator
            t += (-off if low else off) * mp.exp(t - (a - 1) * mp.log(t) + mp.loggamma(a))
        return fixed(mp.sqrt(2 * t))


def short(d, sigma, count):
    """y of one trial."""
    wide, out = isqrt(sigma * sigma - 256 << 192), []
    for _ in range(count):
        c = wide * normal(d) + 2**191
        out.append(near(d, c >> 192, (c % 2**192 - 2**191) / 2**192))
    return out


def coin(d, e, slack=True):
    low, high, e = num(d.read(16)), num(d.read(16)) >> 8, Fraction(e)
    whole = e.numerator // e.denominator
    gap = fixed(mp.mpf(2) ** (mp.mpf(whole) - mp.mpf(e.numerator) / e.denominator), 120) + 1024 * slack - high
    need(abs(gap) > 2**40 or e == whole, "a coin too near its chance")
    return low % 2**whole == 0 and whole <= 128 and gap > 0


# ---- the rotation of G4, on whole arrays
def m(a, b):
    a1, a0, b1, b0 = a >> 24, a & 2**24 - 1, b >> 24, b & 2**24 - 1
    return a1 * b1 + (a1 * b0 + a0 * b1 + (a0 * b0 + 2**47 >> 24) >> 24)


quot = lambda a, b: np.sign(a) * (abs(a) // b)


def over(high, shift, b, guess):
    """floor(high 2^shift / b), from a guess that is off by a few units. The rest fits a word, so products may wrap."""
    guess = np.floor(guess).astype(np.int64)
    return guess + ((high << shift) - guess * b) // b


def pairs(x, y):
    x = x + np.uint64(1)
    e = 28 + sum((x >> np.uint64(b) > 0).astype(np.int64) for b in range(29, 64))
    w = (x >> np.maximum(e - 48, 0).astype(np.uint64) << np.maximum(48 - e, 0).astype(np.uint64)).astype(np.int64)
    t = over(w - 2**48, 48, w + 2**48, (w - 2**48) * 2.0**48 / (w + 2**48))
    s, u, tt = 0, t, m(t, t)
    for i in range(16):
        s, u = s + u // (2 * i + 1), m(u, tt)
    n = -2 * (2 * s + (e - 64) * C.LN2)
    r = np.sqrt(n * 2.0**48).astype(np.int64)
    r -= (n << 48) - r * r < 0
    r += (n << 48) - r * r > 2 * r
    v = (y >> np.uint64(16)).astype(np.int64)
    o = v >> 45
    a = m(np.where(o % 2, 2**45 - v % 2**45, v % 2**45), np.int64(C.PI2))
    aa, c, s, tc, ts = m(a, a), 2**48, a, np.full_like(a, 2**48), a
    for j in range(1, 9):
        tc, ts = -quot(m(tc, aa), (2 * j - 1) * 2 * j), -quot(m(ts, aa), 2 * j * (2 * j + 1))
        c, s = c + tc, s + ts
    c, s = np.where(o % 2, s, c), np.where(o % 2, c, s)
    return np.stack([m(r, np.choose(o // 2, [c, -s, -c, s])), m(r, np.choose(o // 2, [s, c, -s, -c]))], 1).ravel()


@lru_cache(64)
def reflections(toss, i, b):
    words = np.frombuffer(J.G("rotation", J.D("rotations", toss), le(i, 8), le(b, 8)).read(16 * 17500), "<u8").reshape(-1, 2)
    g, at, out = pairs(*words[words[:, 0] >= 2**28].T) + 2**19 >> 20, 0, []
    for size in range(257, 0, -1):
        while True:
            x, at = g[at:at + size].copy(), at + size + size % 2
            need(at <= len(g), "too few pairs were read")
            if (n := 4 * obj(x).dot(obj(x))) >= size << 56:
                break
        out.append((1 if x[0] >= 0 else -1, x))
        x[0] += out[-1][0] * ((isqrt(n) + 1) // 2)
    return out


@lru_cache(64)
def rotation(toss, i, b):
    M = np.zeros((257, 257), np.int64)
    for t, (s, v) in reversed(list(enumerate(reflections(toss, i, b)))):
        M[t, t], w, part = -s << 40, v + 4 >> 3, M[t:, t:]
        high, low, n = w @ (part >> 20), w @ (part & 2**20 - 1), int(w @ w)
        sign = np.where(high * 2.0**20 + low < 0, -1, 1)
        high, low = sign * high, sign * low
        a = sign * over((high << 20) + low, 21, n, (high * 2.0**20 + low) * 2.0**21 / n)
        part -= np.outer(w, a) + 2**19 >> 20
    u = np.frombuffer(J.H("rotation-round", toss, le(i, 2), le(b, 4)).read(4 * 257**2), "<u4").reshape(257, 257) % 2**27
    return M + u >> 27


def turned(toss, i, b, directions):
    """O times each column."""
    steps = reflections(toss, i, b)
    y = -obj(s for s, _ in steps)[:, None] * directions
    for t, (_, v) in reversed(list(enumerate(steps))):
        v = v.astype(object)
        y[t:] -= np.outer(v, (v.dot(y[t:]) << 41) // v.dot(v)) + 2**39 >> 40
    return y


# ---- products in the ring through matrices of floats, on limbs of 20 bits, so that each sum is exact
PLACE = np.arange(256)[:, None] - np.arange(256)
cyclic = lambda p: np.where(PLACE >= 0, 1.0, -1.0) * np.asarray(p, float)[PLACE % 256]


def limbs(x, count=6):
    need(abs(x).max() < 2 ** (20 * count), "a value outgrows its limbs")
    return [(x >> 20 * i & (2**20 - 1 if i < count - 1 else -1)).astype(float) for i in range(count)]


def times(left, x):
    return sum(obj(a @ v) << 20 * (i + j) for j, v in enumerate(limbs(x)) for i, a in enumerate(left))


COS = np.array([fixed(mp.cospi(mp.mpf(i) / 256), 128) for i in range(512)], object)[np.outer(2 * np.arange(128) + 1, np.arange(128)) % 512]
full = lambda half: np.concatenate([half, [0], -half[:0:-1]])


class Shape:
    """What a party forms from rest and kappa: the variances, kappa^-1 / D and phi / D^2."""

    def __init__(s, group, key):
        r, D = key.row, key.scale
        cells = lambda d: (12 * d * d - r.size * 4092**2, 12 * r.size)
        s.r, s.v = r, [C.less(v) for v in ((r.dev1**2, r.size), cells(r.dev0), cells(r.dev2))]
        s.parts = slice(0, 256 * r.l), slice(256 * r.l, 256 * r.l + 256), slice(256 * r.l + 256, None)
        need(abs(key.rest).max() < 2**21, "a long rest")
        s.X, s.kappa = np.vstack([cyclic(p) for p in key.rest]), full(np.array(key.kappa, np.int64))
        s.A = np.block([[cyclic(p) for p in line] for line in group.A])
        values = lambda p: [mp.mpf(v) / 2**128 for v in COS.dot(np.append(p[0], 2 * p[1:128]))]
        back = lambda v: [cyclic(x) for x in limbs(full(COS.T.dot(obj(fixed(x, 128) for x in v)) + 2**166 >> 167))]
        s.scale = 6 * 2**21 / (r.m0 * mp.log(2))
        root = mp.sqrt(1 + r.m1 * mp.log(2) / (3 * 2**16))
        K = [x / (s.scale * root) for x in values(obj(key.kappa))]
        gamma = [x / (2**160 * D * D) for x in values(s.weighed(key.rest.ravel(), 160))]
        s.inverse = back([root / (x * D) for x in K])
        s.phi = back([1 / (x * x * (1 + mp.sqrt(max(1 - g / (x * x), 0))) * D * D) for x, g in zip(K, gamma)])

    def weighed(s, y, bits=96):
        """The sum of x_j* y_j / sigma_j^2, on the scale D."""
        high, low = y >> 10, y & 1023
        return sum((((obj(s.X[p].T @ high[p]) << 10) + obj(s.X[p].T @ low[p])) * den << bits) // top for p, (top, den) in zip(s.parts, s.v))

    def draw(s, d):
        r, (v1, v0, v2) = s.r, s.v
        while (n := sample_from(SimpleNamespace(n1=256 * r.l, n2=256 * r.k), d.read(64 * 136 * ((r.l + r.k) // 2)), v1, v2)) is None:
            pass
        while v0 != v2:
            count = 369 + 4 * sum(ladder(*v0))
            planes = np.unpackbits(np.frombuffer(d.read(8 * count), np.uint8), bitorder="little").reshape(count, 64).T
            one = sample_from(SimpleNamespace(n1=256, n2=0), np.packbits(planes, axis=1, bitorder="little").tobytes(), v0, v0)
            if one is not None:
                n[s.parts[1]] = one
                break
        return n

    def nonce(s, d, g):
        """Steps 4 to 7: the first part of the nonce, and the cells."""
        while True:
            n = s.draw(d)
            h = times(s.inverse, g[:256]) - times(s.phi, s.weighed(n)) + 2**111 >> 112
            part, frac = 0, 0
            for i, v in enumerate(limbs(h, 5)):  # x h + 1/2, whose four low limbs lie after the point
                part = (part >> 20) + (s.X @ v).astype(np.int64) + (i == 3) * 2**19
                frac = (frac + part % 2**20) / 2**20 if i < 4 else frac
            y = np.array([near(d, b, f) for b, f in zip((n + part).tolist(), (frac - 0.5).tolist())])
            y1 = y[s.parts[0]]
            image = (((s.A @ (y1 >> 10)).astype(np.int64) % q << 10) + (s.A @ (y1 & 1023)).astype(np.int64) + y[256 * s.r.l:]) % q
            if image.max() < q - 1:
                return y1, image // 4092

    def score(s, d, c, g, rho):
        """The dithered score in units, or None if kappa c passes b."""
        r, kc = s.r, obj(J.mul(s.kappa, c))
        if kc.dot(kc) > r.b**2:
            return None
        inner = mp.mpf(kc.dot(g[:256]) + (isqrt(r.b**2 - kc.dot(kc) << 192) * g[256] >> 96)) / 2**96
        nats = -(inner + r.b**2 / (2 * s.scale)) / s.scale + mp.mpf(r.lift) / 2**80 - mp.mpf(rho * rho * r.half_t) / 2**288
        x = (nats + mp.mpf(normal(d)) / 2**110 - mp.mpf(2) ** -29) * (3 * 2**37) / mp.log(2) + mp.mpf(1) / 2
        need(2**-22 < mp.frac(x) < 1 - 2**-22, "a score too near a tie")
        return int(mp.floor(x))
