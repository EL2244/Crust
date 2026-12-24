#!/usr/bin/env python3
# A bound on the rounding error of commit (arith.h) and commitT (kernels.h), for every key and every column with entries in [-b, b].
# The argument is in README.md. Errors are in the standard model fl(x op y) = (x op y)(1 + d), |d| <= u; fusing a multiplication
# with an addition only removes a rounding. Nothing underflows: the inputs are integers and a path has fewer than 40 operations.
from fractions import Fraction as Fr

u = Fr(1, 2**53)
SQRT2, SQRT3 = Fr(14143, 10000), Fr(17321, 10000)     # upper bounds
gamma = lambda k: k * u / (1 - k * u)

mu = 21 * u                                           # |stored twiddle - exact twiddle|; rounding_test.cpp measures it
twiddle = lambda m: m + SQRT2 * gamma(2) * (1 + m)    # relative error of a complex product with a twiddle of error m
# A radix-3 butterfly has norm sqrt(3) and at most four roundings on a path, counting that of the constant sqrt(3)/2.
# With absolute values its rows and columns sum to at most 2 + sqrt(3), which bounds the norm of the error matrix.
butterfly = gamma(4) * (2 + SQRT3) / Fr(1732, 1000)
forward = (1 + gamma(2)) * (1 + twiddle(mu))**4 * (1 + butterfly)**4 - 1    # fft81, in the 2-norm
inverse = (1 + twiddle(mu))**4 * (1 + butterfly)**4 - 1                     # ifft81 before its last loop, in the 2-norm
last = (1 + twiddle(mu + u * (1 + mu))) * (1 + gamma(3)) - 1                # the last loop of ifft81


def bound(rows, roundings, key, b):
    """rows products summed with at most that many roundings on a path; key and column entries at most key and b in size"""
    total = rows * (81 * 81 * 3) * key * b            # sum over rows of |K|_2 |X|_2, with |X|_2 <= 9 * 9 * sqrt(3) * b
    rho = (1 + forward)**2 * (1 + SQRT2 * gamma(roundings)) - 1
    back = (1 + 9 * inverse) * (1 + last) - 1
    return (2 * SQRT3 / 3) / 81 * total * (rho + (1 + rho) * back)


print(f"in units of u = 2^-53: twiddles {float(mu / u):.0f}, forward {float(forward / u):.0f}, inverse {float(inverse / u):.0f}, last loop {float(last / u):.0f}")
for limbs, key in ((2, 2**17), (1, 2**35)):
    for name, rows, roundings, bs in (("commit", 2048, 2 * 2048, (2, 8)), ("commitT", 128, 128 + 1, (8, 128))):
        for b in bs:
            e = bound(rows, roundings, key, b)
            size = 2 * 162 * rows * key * b           # the largest exact coefficient
            print(f"LIMB={limbs} {name:7} {rows:4} rows, entries up to {b:3}: error at most {float(e):.3g}, "
                  f"coefficients below 2^{size.bit_length()}, {'exact' if e < Fr(1, 2) else 'no guarantee'}")
