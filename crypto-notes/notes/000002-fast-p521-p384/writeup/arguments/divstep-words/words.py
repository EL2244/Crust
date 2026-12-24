#!/usr/bin/env python3
"""Small facts of chapter 7, run against the rules on integers."""
import random, statistics
from fractions import Fraction as Q
p384 = 2**384 - 2**128 - 2**96 + 2**32 - 1; p521 = 2**521 - 1; R = random.Random(7)
def signed(x, w=64): x &= 2**w - 1; return x - (x >> w - 1 << w)

def half(j, c, f, g):
    if g & 1 == 0: return c + 1, f, g // 2
    return (-c, g, (g - f) // 2) if c >= 0 else (c + 1, f, (g + f) // 2)
def three(j, c, f, g):
    s, a = (-1, -1, 1)[j % 3], (0, 1, 1)[j % 3]
    if g & 1 == 0: return c + a, f, g // 2
    return (-c, g, (g + s * f) // 2) if c >= 0 else (c + a, f, (g + s * f) // 2)
def run(rule, f, g, steps=None, clamp=None):
    "f and the number of steps, at g = 0 or at the given count"
    c = j = 0
    while g and j != steps:
        c, f, g = rule(j, c, f, g); j += 1
        if clamp and j % 51 == 0: c = max(-clamp - 1, min(clamp, c))
    return f, j
until_zero = lambda rule, f, g: run(rule, f, g)[1]

# the half-delta step in four 32-bit lanes
sign = lambda a, b: -a if b < 0 else a if b > 0 else 0
bad = 0
for _ in range(20000):
    c = R.choice([R.randrange(-30, 30), R.randrange(-1300, 1300)])
    f, g = (R.choice([R.randrange(-2**24, 2**24), -2**24, 2**24 - 1, -2**24 + 1, 0, 1, -1]) for _ in "fg"); f |= 1
    A, B, z, f0, g0 = [64 * f, 2**25, 0, 0], [128 * g, 0, 0, 2**26], 2 * c + 1, f, g
    for j in range(25):
        m = signed((B[0] & 255) << 24, 32); w = sign(z, m); H = [x >> 1 for x in B]
        B = [signed(h + sign(a, w), 32) for h, a in zip(H, A)]; A = H if w < 0 else A
        z = signed(max(z % 2**32, w % 2**32) + 2, 32); c, f, g = half(j, c, f, g)
    bad += (A[0], B[0], z) != (64 * f, 128 * g, 2 * c + 1) or A[1] * f0 + A[3] * g0 != f << 25 or B[1] * f0 + B[3] * g0 != g << 26
print("step in vector lanes, 25 steps: wrong in", bad, "of 20000 inner batches")

# -1/f to 5, 15 and 30 bits
ok5 = all((f * (3 * f ^ -4) + 1) % 32 == 0 for f in range(1, 32, 2)); bad = 0
for _ in range(20000):
    f = R.randrange(2**30) | 1; w = 3 * f ^ -4; h = f * w; w *= h * (h + 3) + 3; bad += (f * w + 1) % 2**15 != 0
    w *= 2 + f * w; bad += (f * w + 1) % 2**30 != 0
print("short inverse: 5 bits for all odd f:", ok5, "; 15 and 30 bits: wrong in", bad, "cases")

# a product split by two fused multiply-adds (exact arithmetic, one rounding to nearest)
fma = lambda a, b, c: Q(float(Q(a) * b + c))
bad = 0
for _ in range(20000):
    i = R.randrange(1, 11); u = R.choice([R.randrange(-2**50, 2**50), 2**50, -2**50 + 1])
    x = R.choice([R.randrange(-2**51, 2**51), 2**51 - 1, -2**51 + 1]) << 50 * (i - 1); C = 3 << 51 + 50 * i
    h = fma(u, x, C) - C; l = fma(u, x, -h)
    bad += h % 2**(50 * i) != 0 or h + l != u * x or abs(l) > 2**(50 * i - 1)
print("split in double precision, |u| <= 2^50, limbs below 2^51: wrong in", bad, "of 20000 products")

# the rule without a counter
none = lambda j, c, f, g: (0, g, (g - f) // 2) if g & 1 else (0, f, g // 2)
print("no counter, (2^n - 1, 1) takes n (n + 1) / 2 steps for n = 1, 14, .., 521:", all(until_zero(none, 2**n - 1, 1) == n * (n + 1) // 2 for n in range(1, 522, 13)))

# a counter cut to 63 once a batch, the excess dropped
for name, p, k, n in (("P-384", p384, 381, 1020), ("P-521", p521, 498, 1377)):
    print("period three, %s, x = 3 * 2^%d: g = 0 after %d steps; with a saturating counter after %d, and f has %d bits after %d" % (
        name, k, until_zero(three, p, 3 << k), run(three, p, 3 << k, None, 63)[1], run(three, p, 3 << k, n, 63)[0].bit_length(), n))

# batches that an exit at g = 0 saves, and the point 2^-64 of a normal tail
z = -statistics.NormalDist().inv_cdf(2.0**-64)
for name, rule, p, size, count, bound in (("half-delta", half, p384, 52, 17, 883), ("half-delta", half, p521, 50, 24, 1199), ("period three", three, p384, 51, 20, 1014), ("period three", three, p521, 51, 27, 1377)):
    v = [until_zero(rule, p, R.randrange(1, p)) for _ in range(4000)]; m, s = statistics.mean(v), statistics.pstdev(v)
    saved = [count + n // -size for n in v]
    print("%s, %d bits: g = 0 after %.0f +- %.1f steps; saved of %d batches of %d: %s; normal tail at 2^-64: %.0f, %.1f%% below %d" % (
        name, p.bit_length(), m, s, count, size, ", ".join("%d in %.0f%%" % (k, saved.count(k) / 40) for k in sorted(set(saved))), m + z * s, 100 - 100 * (m + z * s) / bound, bound))
