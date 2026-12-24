#!/usr/bin/env python3
"""Writes the constant tables of code/glaze/core/src/tables.rs: the 64 ends of the shells for the radius (quantiles of
the chi distribution with 257 degrees of freedom, in 64 bits after the point and outward on the grid of 2^-10), the
128 points of the comb (read from comb-128.txt, in units of ln 2 / (3 * 2^37)), the masses of the discrete Gaussian
that rounds a nonce with the Chebyshev series of its chance to keep a value, and the series of the radius and
of normal values by inversion.
Run: python3 code/calc/variants/glaze_tables.py > code/glaze/core/src/tables.rs   (needs mpmath; then cargo fmt)
     python3 code/calc/variants/glaze_tables.py points > code/glaze/core/vectors/exact.txt   (exact values for tests)
"""
import os
import random
import sys
from mpmath import mp, mpf, gammainc, loggamma, sqrt, floor, ceil, nint, log, exp, cos, pi, quad, ncdf, npdf

mp.prec = 256
A = mpf(257) / 2


def quantile(p_low, p_high):
    """The x with P(chi_257 <= x) = p_low, given also 1 - p_low = p_high for precision in the upper tail."""
    if p_low <= mpf(1) / 2:
        f = lambda y: gammainc(A, 0, y, regularized=True) - p_low
    else:
        f = lambda y: gammainc(A, y, mp.inf, regularized=True) - p_high
    lo, hi = mpf(1), mpf(1000)
    assert f(lo) * f(hi) < 0
    for _ in range(400):
        mid = (lo + hi) / 2
        if f(mid) * f(lo) > 0:
            lo = mid
        else:
            hi = mid
    return sqrt(2 * (lo + hi) / 2)


pts = [quantile(mpf(2) ** -78, 1 - mpf(2) ** -78)]
for k in range(1, 32):
    pts.append(quantile(mpf(k) / 32, 1 - mpf(k) / 32))
for k in range(1, 32):
    p = mpf(31) / 32 + mpf(k) / 1024
    pts.append(quantile(p, (mpf(32 - k)) / 1024))
pts.append(quantile(1 - mpf(2) ** -78, mpf(2) ** -78))
assert len(pts) == 64 and all(pts[i] < pts[i + 1] for i in range(63))

# The radius by inversion. With q = F(rho) in shells 0 to 15 and q = 1 - F(rho) above them, q lies in [2^-78, 1/2], and
# rho is a function of l = -log2 q on each side. The inverse of F is singular only at 0, 1 and -1, so this function is
# analytic for Re l > 0, and its Chebyshev series on the pieces [2^i, 2^(i+1)] all gain about 2.6 bits a term. The same
# holds for a normal value z >= 0 and q = 1 - Phi(z).
WIDE, TERMS = 112, 32
LEVEL = [mpf(2) ** -78] + [mpf(k) / 32 for k in range(1, 32)] + [mpf(992 + k) / 1024 for k in range(1, 32)]
LEVEL.append(1 - mpf(2) ** -78)


def density(r):
    return exp(256 * log(r) - r * r / 2 - loggamma(A) - (A - 1) * log(2))


def tail_of(r, high):
    """1 - F(r) if high, else F(r)."""
    return gammainc(A, r * r / 2, mp.inf, regularized=True) if high else gammainc(A, 0, r * r / 2, regularized=True)


def radius(l, high):
    """The r with tail_of(r, high) = 2^-l, by bisection and then Newton's rule on the logarithm."""
    lo, hi = mpf(5), mpf(30)
    with mp.workprec(64):
        for _ in range(20):
            mid = (lo + hi) / 2
            if (log(tail_of(mid, high), 2) + l < 0) == high:
                hi = mid
            else:
                lo = mid
    r = (lo + hi) / 2
    for _ in range(20):
        q = tail_of(r, high)
        step = (log(q) + l * log(2)) * q / density(r) * (-1 if high else 1)
        r -= step
        if abs(step) < mpf(2) ** -200:
            return r
    raise ArithmeticError(l)


def exact(s, u):
    """F^-1(p_s + u (p_(s+1) - p_s)) for u / 2^128."""
    p = LEVEL[s] + mpf(u) / 2 ** 128 * (LEVEL[s + 1] - LEVEL[s])
    return radius(-log(1 - p if s >= 16 else p, 2), s >= 16)


def normal(l):
    """The z with 1 - Phi(z) = 2^-l, by Newton's rule on the logarithm, which is concave."""
    z = sqrt(2 * l * log(2))
    for _ in range(40):
        q = ncdf(-z)
        step = (log(q) + l * log(2)) * q / npdf(z)
        z += step
        if abs(step) < mpf(2) ** -200:
            return z
    raise ArithmeticError(l)


def series(f, terms=TERMS):
    """The first Chebyshev coefficients of f on [-1, 1] with WIDE bits after the point, and a figure for the
    error: the larger of the sum of the dropped coefficients up to degree 47 and the error at 50 other points."""
    n = 48
    angle = [pi * (2 * j + 1) / (2 * n) for j in range(n)]
    value = [f(cos(a)) for a in angle]
    c = [sum(v * cos(k * a) for v, a in zip(value, angle)) * (2 if k else 1) / n for k in range(n)]
    kept = [int(nint(x * 2 ** WIDE)) for x in c[:terms]]
    error = sum(abs(x) for x in c[terms:])
    for j in range(50):
        a = pi * j / 49
        error = max(error, abs(sum(x * cos(k * a) for k, x in enumerate(kept)) / 2 ** WIDE - f(cos(a))))
    return kept, error


def points():
    print("# Written by code/calc/variants/glaze_tables.py points.")
    print("# r, a shell s, 2^128 u in hexadecimal, and round(2^72 F^-1(p_s + u (p_(s+1) - p_s))).")
    print("# m, a shell, and the mean and variance of chi_257 within it.")
    print("# z, 192 bits in hexadecimal (a sign, then x), and round(2^88 z) for |z| = Phi^-1(1 - (x + 1) / 2^192).")
    print("# k, an integer i, and round(2^88 exp(i / 32 - 7 / 16)).")
    draws, top = random.Random(257), 2 ** 128 - 1
    for s in range(63):
        us = [0, 1, 2 ** 64, 2 ** 127, top - 2 ** 64, top] + [draws.getrandbits(128) for _ in range(4)]
        if s in (0, 62):
            # Every depth of the tail, and both sides of each end of a piece.
            deep = [draws.getrandbits(128) >> k for k in range(1, 128, 2)]
            for l in (16, 32, 64) if s else (8, 16, 32, 64):
                end = int((mpf(2) ** -l - LEVEL[0]) / (LEVEL[s + 1] - LEVEL[s]) * 2 ** 128)
                deep += [end - 1, end, end + 1]
            us += [top - u for u in deep] if s else deep
        for u in us:
            print("r %d %032x %d" % (s, u, int(nint(exact(s, u) * 2 ** 72))))
    for s in range(63):
        cuts = [pts[s] + (pts[s + 1] - pts[s]) * j / 8 for j in range(9)]
        mass = LEVEL[s + 1] - LEVEL[s]
        mean = quad(lambda r: r * density(r), cuts) / mass
        print("m %d %.15e %.15e" % (s, mean, quad(lambda r: (r - mean) ** 2 * density(r), cuts) / mass))
    xs = [2 ** 96, 2 ** 96 + 1, 2 ** 191 - 2, 2 ** 191 - 1]
    xs += [2 ** (192 - l) + j for l in (2, 4, 8, 16, 32, 64) for j in (-2, -1, 0)]
    xs += [2 ** (190 - k) + draws.getrandbits(190 - k) for k in list(range(95)) + [0, 1, 2, 3] * 20]
    for x in xs:
        sign = draws.getrandbits(1)
        z = normal(192 - log(x + 1, 2)) * (1 - 2 * sign)
        print("z %048x %d" % (sign << 191 | x, int(nint(z * 2 ** 88))))
    for i in range(-16, 17):
        print("k %d %d" % (i, int(nint(exp(mpf(i) / 32 - mpf(7) / 16) * 2 ** 88))))


if sys.argv[1:] == ["points"]:
    points()
    sys.exit(0)

comb = [int(x) for x in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "comb-128.txt")).read().split()]
assert len(comb) == 128 and all(0 <= c < 3 * 2 ** 37 for c in comb)

print("//! Constant tables, written by code/calc/variants/glaze_tables.py. Do not edit by hand.")
print()
print("/// The 64 ends of the 63 shells of the radius: quantiles of chi_257 at 2^-78, k/32 (k = 1..31),")
print("/// 31/32 + k/1024 (k = 1..31) and 1 - 2^-78, with 64 bits after the point, truncated.")
print("pub const ENDS: [i128; 64] = [")
for p in pts:
    print("    %d," % int(floor(p * 2 ** 64)))
print("];")
print()
print("/// The lower end of each shell on the grid of 2^-10, rounded down.")
print("pub const LOW: [u32; 63] = [" + ", ".join(str(int(floor(p * 1024))) for p in pts[:-1]) + "];")
print("/// The upper end of each shell on the grid of 2^-10, rounded up.")
print("pub const HIGH: [u32; 63] = [" + ", ".join(str(int(ceil(p * 1024))) for p in pts[1:]) + "];")
print()
print("/// The 128 points of the comb, in units of ln 2 / (3 * 2^37), all below ln 2.")
print("pub const COMB: [u64; 128] = [")
for i in range(0, 128, 8):
    print("    " + ", ".join(str(c) for c in comb[i:i + 8]) + ",")
print("];")
print()
weight = [exp(-mpf(y * y) / 512) for y in range(400)]
mass = [int(floor(w / (2 * sum(weight) - 1) * 2 ** 128)) for w in weight[:225]]
assert 0 < 2 ** 128 - (2 * sum(mass) - mass[0]) < 449
print("/// floor(2^128 P(y)) for y = 0..=224, with P the discrete Gaussian of deviation 16 on the integers.")
print("#[rustfmt::skip]")
print("pub const ROUND: [u128; 225] = [")
for i in range(0, 225, 3):
    print("    " + ", ".join(str(m) for m in mass[i:i + 3]) + ",")
print("];")
print()


def bits(error):
    return "2^%.1f" % (ceil(log(error, 2) * 10) / 10)


def show(name, rows):
    """A table of one series, or of one series a piece, three coefficients a line."""
    flat = isinstance(rows[0], int)
    print("#[rustfmt::skip]")
    shape = "[i128; %d]" % len(rows) if flat else "[[i128; %d]; %d]" % (len(rows[0]), len(rows))
    print("pub const %s: %s = [" % (name, shape))
    for row in [rows] if flat else rows:
        lines = [", ".join(str(c) for c in row[i:i + 3]) for i in range(0, len(row), 3)]
        print("    " + ",\n    ".join(lines) + "," if flat else "    [" + ",\n     ".join(lines) + "],")
    print("];")


keep, keep_error = series(lambda t: exp(t / 2 - mpf(7) / 16), 16)
log2, log2_error = series(lambda x: -log((3 + x) / 4, 2))
low = [series(lambda t: radius(2 ** i * (3 + t) / 2, False)) for i in range(7)]
high = [series(lambda t: radius(2 ** i * (3 + t) / 2, True)) for i in range(7)]
gauss = [series(lambda t: normal(2 ** i * (3 + t) / 2)) for i in range(7)]
radius_error, normal_error = max(e for _, e in low + high), max(e for _, e in gauss)
# The whole error before the last rounding: the series, the logarithm's error times the steepest slope, which a
# log-concave density has at the median, and the arithmetic.
assert radius_error + log2_error * log(2) / (2 * density(pts[16])) + mpf(2) ** -96 < mpf(2) ** -82
assert normal_error + log2_error * log(2) / (2 * npdf(0)) + mpf(2) ** -96 < mpf(2) ** -82
print("// Chebyshev series on [-1, 1], with %d bits after the point." % WIDE)
print()
print("/// exp(t / 2 - 7 / 16), within %s." % bits(keep_error))
show("KEEP", keep)
print()
print("/// -log2((3 + x) / 4), within %s." % bits(log2_error))
show("LOG2", log2)
print()
print("/// The radius rho with F(rho) = 2^-l, for F the distribution function of chi_257. Row i holds the series in")
print("/// t = 2^(1 - i) l - 3 for l in [2^i, 2^(i + 1)], within %s." % bits(radius_error))
show("RADIUS_LOW", [row for row, _ in low])
print()
print("/// The same for 1 - F(rho) = 2^-l.")
show("RADIUS_HIGH", [row for row, _ in high])
print()
print("/// The same for the normal value z with 1 - Phi(z) = 2^-l, within %s." % bits(normal_error))
show("NORMAL", [row for row, _ in gauss])
