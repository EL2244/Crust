"""The integer programs of proofs/pingo-fixed.md. Each operation is exact on integers; >> and // round down."""
from fractions import Fraction
from math import factorial, isqrt

import numpy as np
from mpmath import mp, mpf

mp.prec = 640
LAM = mp.log(2) / 256  # the unit of scores, in nats
M, CUT = 2**32, mpf(2)**-86
TAILS = [Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(3, 8), Fraction(1, 4), Fraction(5, 32), Fraction(3, 32), Fraction(3, 64),
         Fraction(3, 128), Fraction(5, 512)] + [Fraction(1, 2**e) for e in (8, 10, 13, 17, 23, 32)] + [Fraction(0)]
START = [int(M * p) for p in TAILS]
real, down, near, obj = (lambda x: mpf(x.numerator) / x.denominator), (lambda x: int(mp.floor(x))), (lambda x: int(mp.nint(x))), (lambda x: np.array(list(map(int, x)), dtype=object))


def tail(r):
    """The chance that a chi value with 257 degrees of freedom passes r, in closed form."""
    term = total = r
    for k in range(1, 128):
        term = term * r * r / (2 * k + 1)
        total += term
    return mp.erfc(r / mp.sqrt(2)) + mp.sqrt(2 / mp.pi) * mp.exp(-r * r / 2) * total


NORM = 2**mpf(127.5) * mp.gamma(mpf(257) / 2)
density = lambda r: r**256 * mp.exp(-r * r / 2) / NORM


def end(p):
    r, goal = mpf(16), mp.log(CUT + (1 - CUT) * real(p))
    for _ in range(40):
        r += (mp.log(tail(r)) - goal) * tail(r) / density(r)
    return r


ENDS = [end(p) for p in TAILS[1:]]  # shell l ends at ENDS[l]
HIGH = [-down(-4096 * q) for q in ENDS]
LO, HI = [8 << 112] + [-down(-q * 2**112) for q in ENDS[:-1]], [down(q * 2**112) for q in ENDS]
MASS = [(1 - CUT) * real(a - b) for a, b in zip(TAILS, TAILS[1:])]
scale = lambda l, rate=32: (mpf(HI[l] - LO[l]) / 2**112 / (rate * MASS[l] * NORM))**(mpf(1) / 256) * mp.exp(mpf(-5) / 4)
K = [down(2**124 * scale(l)) for l in range(16)]
EXP = [2**120 // factorial(k) for k in range(29)]
KEEP = [down(2**80 * mp.exp(mpf(-7) / 8 - mpf(1) / 2048) / factorial(k)) for k in range(22)]
UP = [0] + [down(2**80 * LAM**k / factorial(k) / mp.expm1(LAM)) for k in range(1, 9)]
DITHER = 2 / LAM * mp.log(mp.sinh(LAM / 2**11) / (LAM / 2**11))
COS = obj(near(2**120 * mp.cos(mp.pi * j / 256)) for j in range(512))
AT = COS[np.outer(2 * np.arange(128) + 1, np.arange(128)) % 512]  # row k, column t
UNIT = 2**14 / LAM  # the scale of kappa, of the pad and of B
N16 = mp.nsum(lambda v: mp.exp(-v * v / 512), [-mp.inf, mp.inf])
ROUND = np.cumsum(obj(down(2**128 * mp.exp(mpf(-v * v) / 512) / N16) for v in range(-224, 225)))


def horner(c, x, bits):
    e = 0
    for a in reversed(c):
        e = a + (e * x >> bits)
    return e


def direction(rng):
    """A unit vector with 80 bits after the point, and the coins that it kept."""
    while True:
        s = sorted(rng.getrandbits(192) for _ in range(128))
        if 2**192 - s[-1] <= 2**191:
            break
    z, pairs = [], []
    for a, b in zip([0] + s, s + [2**192]):
        while True:
            x, y = rng.getrandbits(105) - 2**104, rng.getrandbits(105) - 2**104
            if 2**204 + 2**106 <= x * x + y * y <= 2**208 - 2**106:
                break
        r, n = isqrt(b - a), isqrt(x * x + y * y) << 16
        z += [x * r // n, y * r // n]
        pairs.append((x, y))
    inverse = 2**192 // isqrt(sum(v * v for v in z[:257]) << 32)
    return obj(v * inverse >> 96 for v in z[:257]), s, pairs


rounded = lambda hat, rng: obj((v >> 35) + rng.getrandbits(32) >> 32 for v in hat)
shell = lambda rank: sum(rank < t for t in START[1:16])


def accept(l, rho, scales=K):
    e = horner(EXP, 5 * 2**117 + (-rho * rho >> 114), 120)
    h = (scales[l] * rho >> 116) * (e * e >> 120) >> 120
    for _ in range(8):
        h = h * h >> 120
    return h


def radius(l, rng, scales=K):
    """A radius in shell l with 112 bits after the point, the word behind it, and the count of tries."""
    tries = 0
    while True:
        word, tries = rng.getrandbits(128), tries + 1
        rho = LO[l] + ((HI[l] - LO[l]) * word >> 128)
        if rng.getrandbits(120) < accept(l, rho, scales):
            return rho, word, tries


quot = lambda a, b: abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
m48 = lambda a, b: a * b + 2**47 >> 48


def pair(rng):
    """Two normal values for the public rotation, as Glaze's program makes them."""
    while True:
        x, v = rng.getrandbits(64), rng.getrandbits(64) >> 16
        if x >= 2**28:
            break
    e = (x + 1).bit_length() - 1
    m = (x + 1 << 48) >> e
    t = ((m - 2**48) << 48) // (m + 2**48)
    s, u, t2 = 0, t, m48(t, t)
    for i in range(16):
        s, u = s + u // (2 * i + 1), m48(u, t2)
    r, o = isqrt(-2 * (2 * s + (e - 64) * 195103586505167) << 48), v >> 45
    w = v - (o << 45)
    a = m48(2**45 - w if o % 2 else w, 1768559438007110)
    c, s, tc, ts, a2 = 2**48, a, 2**48, a, m48(a, a)
    for j in range(1, 9):
        tc, ts = quot(-m48(tc, a2), (2 * j - 1) * 2 * j), quot(-m48(ts, a2), 2 * j * (2 * j + 1))
        c, s = c + tc, s + ts
    c, s = (s, c) if o % 2 else (c, s)
    c, s = ((c, s), (-s, c), (-c, -s), (s, -c))[o // 2]
    return m48(r, c), m48(r, s)


def expand(rng):
    """The reflections and signs of a rotation, whether it is void, and the shift, which is read first."""
    vs, signs, total, shift = [], [], 0, rng.getrandbits(128) % 2**32  # two words, of which 32 bits are read
    for m in range(257, 0, -1):
        while True:
            x = [g + 2**19 >> 20 for _ in range((m + 1) // 2) for g in pair(rng)][:m]
            n = sum(v * v for v in x)
            if 4 * n >= m << 56:
                break
        signs.append(1 if x[0] >= 0 else -1)
        x[0] += signs[-1] * ((isqrt(4 * n) + 1) // 2)
        vs.append(obj(x))
        total += n
    return vs, signs, total >= 37600 << 56, shift


def turn(rot, hat):
    y = -obj(rot[1]) * hat
    for t in range(256, -1, -1):
        v = rot[0][t]
        y[t:] -= quot(v @ y[t:] << 41, v @ v) * v + 2**39 >> 40
    return y


def matrix(rot):
    """The matrix of the relation: Glaze's second program, rounded to 24 bits."""
    cols = np.zeros((257, 257), dtype=object)
    cols[range(257), range(257)] = [-s << 40 for s in rot[1]]
    for t in range(256, -1, -1):
        w = rot[0][t] + 4 >> 3
        a = obj(quot(d << 21, w @ w) for d in w @ cols[t:, t:])
        cols[t:, t:] -= np.outer(w, a) + 2**19 >> 20
    return cols + 2**15 >> 16


def mul(a, b):
    full = np.append(np.convolve(a, b), 0)
    return full[:256] - full[256:]


star = lambda a: np.concatenate([a[:1], -a[:0:-1]])
whole = lambda a: np.concatenate([a, [0], -a[:0:-1]])  # the self-adjoint element with these 128 coefficients
roots = lambda a: 2 * (AT @ a) - (a[0] << 120)  # values at the roots, with 120 more bits
back = lambda a: a @ AT  # coefficients, with 127 more bits


def shape(x, D, var, bi):
    """kappa, its inverse and phi for the rest x / D at the variances var, or None if the key check fails."""
    part = (range(5), range(5, 11))
    gamma = sum((sum(mul(x[j], star(x[j])) for j in js)[:128] * v.denominator << 120) // (D * D * v.numerator) for js, v in zip(part, var))
    if max(max(abs(p)) for p in x) > 2**62 or gamma[0] > 2**110:
        return None
    g, reserve = roots(gamma) >> 120, max(1200**2 / var[1], 32 * 1183**2 / var[0])
    big, least = -down(-UNIT**2 / real(1 - reserve)), -down(-UNIT * 2**22)
    goal = obj(max(isqrt(max(a + 512, 0) * big >> 56) + 1, least) for a in g)
    kappa = back(goal) + 2**158 >> 159
    kappa[0] += max(goal - (roots(kappa) >> 88)) + 2**32 >> 32
    square = mul(whole(kappa), whole(kappa))
    room = bi * bi - 49 * square[0]
    if room < 0 or 4476**2 * (square @ square - square[0]**2) > (100 * room)**2:
        return None
    inv = (near(UNIT * 2**96) << 96) // (roots(kappa) >> 24)
    inv2 = inv * inv >> 96
    s = obj(isqrt(2**96 - a << 96) for a in g * inv2 >> 120)
    return kappa, whole(back(inv) >> 127), whole(back((inv2 << 96) // (2**96 + s)) >> 127)


def centre(x, D, var, key, g, n0):
    """The centre of the nonce, with 64 bits after the point."""
    w = sum((sum(mul(star(x[j]), n0[j]) for j in js) * v.denominator << 96) // (D * v.numerator) for js, v in zip((range(5), range(5, 11)), var))
    p = (mul(key[1], g[:256]) << 16) - mul(key[2], w) >> 112
    return [(n0[j] << 64) + mul(x[j], p) // (D << 16) for j in range(11)]


keep = lambda v, f: horner(KEEP, (2 * v * f << 64) - f * f + (897 << 126) >> 57, 80)


def round16(c, rng):
    base = c + 2**63 >> 64
    while True:
        v = int(np.searchsorted(ROUND, rng.getrandbits(128), side="right")) - 224
        if v <= 224 and rng.getrandbits(80) < keep(v, c - (base << 64)):
            return base + v


def nonce(x, D, var, key, g, sample, image, rng):
    while True:
        y = np.array([round16(c, rng) for part in centre(x, D, var, key, g, sample(var)) for c in part])
        if image(y).max() < 8380416:
            return y


def row(b):
    """The integers that a row fixes from its B, a fraction: the bound on the scale of kappa, the constant of (R8) and Theta."""
    bi = down(real(b) * UNIT)
    return bi, near(2**34 * bi * bi * LAM), down(2**63 * (1 + (226 * bi / UNIT / 10**4 + mpf(1) / 10**5) / LAM))


def plain(kc, g, bi):
    """The padded score in units of the grid, with 80 bits after the point."""
    return -((kc @ g[:256] << 64) + isqrt(bi * bi - kc @ kc << 128) * g[256] >> 78) - near(bi * bi * LAM * 2**51)


def score(x, rng):
    while True:
        u1, u2, u = rng.getrandbits(70), rng.getrandbits(70), rng.getrandbits(80)
        if (u1 >> 44, u2 >> 44, u >> 44) not in ((2**26 - 1, 2**26 - 1, 0), (0, 0, 2**36 - 1)):
            break
    y = x + u1 + u2 - 2**70 - near(DITHER * 2**80)
    return (y >> 80) + (u < horner(UP, y % 2**80, 80)), (u1, u2, u)


TRIES = {20: 32, 24: 43, 34: 98, "radius": 34}  # shared_fixed_squares.py proves these counts


def three(n, bits, tries=None):
    """Three squares with the sum n = 1 mod 4, n < 2^bits, by a walk whose count of steps does not depend on n. The square roots and the last pick may branch on n."""
    j = np.arange(tries or TRIES[bits])
    y = np.maximum(isqrt(n) - j, 0)
    m = n - y * y
    u, v, out, found = 0 * j, np.array([isqrt(int(a)) for a in m]), np.zeros((2, len(j)), dtype=np.int64), j < 0
    for step in range(isqrt(2 * len(j) << bits // 2) + 1):
        e = u * u + v * v - m
        out = np.where((e == 0) & ~found, [u, v], out)
        found |= e == 0
        u, v = u + (e <= 0), v - (e > 0)
    first = int(np.argmax(found))
    return [int(y[first]), int(out[0, first]), int(out[1, first])]


def four(n):
    y = isqrt(n) & ~1
    return [y] + three(n - y * y, 34)


def rest(x):
    y1 = isqrt(x)
    y2 = isqrt(x - y1 * y1)
    return [y1, y2, x - y1 * y1 - y2 * y2]


def entries(a, u, rho, n, kc, O, shift, o, sums, consts):
    """The entries of a proof by class, or None if the test of line 4 fails."""
    (bi, half, theta), r, rad = consts, (u + shift) % M, rho + 2**99 >> 100
    l, room, x1 = shell(r), bi * bi - kc @ kc, 8200**2 - a @ a
    pad = isqrt(room)
    f = np.append(kc, pad) @ (O @ a)
    gap, mask = 2**63 * n + half + rad * f, sum(int(s) % 2 << t for t, s in enumerate(sums))
    if not (0 <= x1 < 2**18 and abs(gap) <= theta):
        return None
    big, last = four(4 * r * (START[l] - 1 - r) + 1), rest(theta**2 - gap * gap)
    return dict(direction=a, rank=u, wrap=u + shift >> 32, shell=[int(t == l) for t in range(1, 16)], radius=rad, pad=pad, product=f, gap=gap,
                parity=sums // 2, carry=o + mask - n >> 13, norm_squares=three(4 * x1 + 1, 20), rank_root=big[0], rank_squares=big[1:],
                radius_squares=three(4 * rad * (HIGH[l] - rad) + 1, 34, TRIES["radius"]),
                pad_squares=three(4 * (room - pad * pad) + 1, 24) + three(4 * (2 * pad - room + pad * pad) + 1, 24),
                gap_root=last[0], gap_second=last[1], gap_rest=last[2])
