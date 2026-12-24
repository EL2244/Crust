"""Values for the tests of src/latent.rs, src/latent/direction.rs, src/round.rs and src/score.rs: the integer programs of
proofs/pingo-fixed.md, section 3, and exact values beside them.

Run: python3 tests/latent_points.py > vectors/latent.txt   (needs mpmath; some seconds)
"""
import random
from fractions import Fraction
from math import factorial, isqrt

from mpmath import mp, mpf

mp.prec = 640
CUT, DELTA, NORM = mpf(2)**-86, mp.log(2) / 256, 2**mpf(127.5) * mp.gamma(mpf(257) / 2)
TAILS = [Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(3, 8), Fraction(1, 4), Fraction(5, 32), Fraction(3, 32), Fraction(3, 64),
         Fraction(3, 128), Fraction(5, 512)] + [Fraction(1, 2**e) for e in (8, 10, 13, 17, 23, 32)] + [Fraction(0)]
P = [mpf(x.numerator) / x.denominator for x in TAILS]
down, near = (lambda x: int(mp.floor(x))), (lambda x: int(mp.nint(x)))
density = lambda r: r**256 * mp.exp(-r * r / 2) / NORM
tail = lambda r: mp.gammainc(mpf(257) / 2, r * r / 2, mp.inf, regularized=True)


def end(p):
    """The radius with the chance p above it, under the cut."""
    r = mpf(16)
    for _ in range(30):
        r += (mp.log(tail(r)) - mp.log(CUT + (1 - CUT) * p)) * tail(r) / density(r)
    return r


def horner(c, x, bits):
    e = 0
    for a in reversed(c):
        e = a + (e * x >> bits)
    return e


class Steps:
    def __init__(self, seed):
        self.s = seed

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % 2**64
        return self.s ^ self.s >> 29

    def wide(self):
        return self.next() << 64 | self.next()


draw, ends = random.Random(13), [end(p) for p in P[1:]]
low, high = [8 << 112] + [-down(-q * 2**112) for q in ends[:-1]], [down(q * 2**112) for q in ends]
share = [mpf(high[l] - low[l]) / 2**112 / (32 * (1 - CUT) * (P[l] - P[l + 1])) for l in range(16)]
scale = [down(2**124 * (x / NORM)**(mpf(1) / 256) * mp.exp(mpf(-5) / 4)) for x in share]
print("# Written by tests/latent_points.py.")
print("# l, a shell, its least and greatest radius in units of 2^-112, and its scale.")
for l in range(16):
    print("l", l, low[l], high[l], scale[l])
print("# r, a shell, a radius, 2^120 times the program's chance to keep it, and the exact chance rounded down.")
for l in range(16):
    for rho in [low[l], high[l]] + [draw.randrange(low[l], high[l]) for _ in range(4)]:
        e = horner([2**120 // factorial(k) for k in range(29)], 5 * 2**117 + (-rho * rho >> 114), 120)
        h = (scale[l] * rho >> 116) * (e * e >> 120) >> 120
        for _ in range(8):
            h = h * h >> 120
        print("r", l, rho, h, down(2**120 * density(mpf(rho) / 2**112) * share[l]))
print("# m, a shell, and 2^60 times the mean and the variance of the radius within it.")
with mp.workprec(100):
    for l in range(16):
        cuts = mp.linspace(ends[l - 1] if l else 6, ends[l], 17)
        mass = mp.quad(density, cuts)
        mean = mp.quad(lambda r: r * density(r), cuts) / mass
        print("m", l, near(2**60 * mean), near(2**60 * mp.quad(lambda r: (r - mean)**2 * density(r), cuts) / mass))
print("# a, a seed, a cut of the words, the entries 0, 1, 255 and 256 of the direction, and a sum over all entries.")
for seed, cut in enumerate((0, 0, 0, 1, 30, 58, 62, 63), 1):
    steps = Steps(seed)
    s = [steps.next() >> cut | steps.next() >> cut << 64 | steps.next() >> cut << 128 for _ in range(128)]
    s[0] |= 1 << 191
    s, z = sorted(s), []
    for a, b in zip([0] + s, s + [2**192]):
        while True:
            x, y = (steps.wide() >> 23) - 2**104, (steps.wide() >> 23) - 2**104
            if 2**204 + 2**106 <= x * x + y * y <= 2**208 - 2**106:
                break
        r, n = isqrt(b - a), isqrt(x * x + y * y) << 16
        z += [x * r // n, y * r // n]
    inverse, total = 2**192 // isqrt(sum(v * v for v in z[:257]) << 32), 0
    hat = [v * inverse >> 96 for v in z[:257]]
    for v in hat:
        total = (total * 1000003 + v) % 2**100
    print("a", seed, cut, hat[0], hat[1], hat[255], hat[256], total)
print("# k, a value, a fraction in units of 2^-64, 2^80 times the program's chance to keep it, and the exact one rounded down.")
keep = [down(2**80 * mp.exp(mpf(-7) / 8 - mpf(1) / 2048) / factorial(k)) for k in range(22)]
for v in (-224, -208, -17, -1, 0, 1, 40, 207, 208, 224):
    for f in (-2**63, 2**63 - 1, 0, -1, draw.getrandbits(64) - 2**63, draw.getrandbits(64) - 2**63):
        exact = mp.exp((2 * v * mpf(f) / 2**64 - (mpf(f) / 2**64)**2) / 512 - mpf(7) / 16)
        print("k", v, f, horner(keep, (2 * v * f << 64) - f * f + (897 << 126) >> 57, 80), down(2**80 * exact))
print("# u, x in units of 2^-80, and round(2^88 (exp(delta x) - 1) / (exp(delta) - 1)).")
for x in [0, 1, 2**79, 2**80 - 1] + [draw.getrandbits(80) for _ in range(12)]:
    print("u", x, near(2**88 * mp.expm1(DELTA * x / 2**80) / mp.expm1(DELTA)))
print("# s, a seed, b, the program's padded score, and round(2^80 times the exact one), for kc and g from the seed.")
for seed in range(1, 13):
    b, steps = 250000 + 60000 * seed, Steps(seed)
    kc = [(steps.next() >> 40) % (b // 8) - b // 16 for _ in range(256)]
    g = [(steps.wide() >> 45) - 2**82 for _ in range(257)]
    dot, room = sum(x * y for x, y in zip(kc, g)), b * b - sum(x * x for x in kc)
    program = -((dot << 64) + isqrt(room << 128) * g[256] >> 78) - near(b * b * DELTA * 2**51)
    print("s", seed, b, program, near(-(dot + mp.sqrt(room) * g[256]) / 2**14 - b * b * DELTA * 2**51))
print("# d, round(2^80 (2 / delta) ln(sinh(x) / x)) at x = 2^-11 delta.")
print("d", near(2**80 * 2 / DELTA * mp.log(mp.sinh(DELTA / 2**11) / (DELTA / 2**11))))
