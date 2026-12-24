# Errors of the test in integers: bits at the sample, at zeta and at the points; six = the first coin is drawn with the
# sample.
from math import comb, floor, log2
from fractions import Fraction as F


def lg(x):
    s = x.denominator.bit_length() - x.numerator.bit_length() + 60
    return s - log2((x.numerator << s) // x.denominator) if s > 0 else -log2(x)


def down(x, digits):
    return floor(x * 10**digits + 1e-6) / 10**digits  # rounded down


def chk(n, t, mu, k0, A, rho, s, wp, ep, six=0):
    Q = 2**16
    q = 2**128
    k = k0 * mu
    dl = 128 * mu
    d = k + dl
    r = rho - 1
    i0 = A - d - r
    i8 = -(-i0 // 8) * 8
    assert i0 >= 16 and 2 * s + t <= k
    # b rises in v: sum 80 terms, bound each of the rest by the last
    b = lambda v: F(comb(n, d + v), comb(A - v, d))
    assert n >= 2 * A
    S = b(rho)
    x = S
    for v in range(rho - 1, rho - 81, -1):
        x = x * F((d + v + 1) * (A - v - d), (n - d - v) * (A - v))
        S += x
    S += x * rho
    col = F(wp, q) ** s + F(comb(d + dl + 2 * r + s - 1, s), q**s)
    e = F(1, 2**120) * ep
    e1 = col * (F(Q, Q - 1) * S / e) ** 2
    L = 0
    if six:
        a = A - 33
        L = n * (a - k - 30) // (a * a - n * (k + 30))
        assert a * a > n * (k + 30)
        e1 += F(8 * L, q)
    e6 = b(rho) / Q**rho + e + F(1, q) + F(max(k0 + 242, 128 + 128 * ((r + dl) // i8)), q - 2**64)
    assert F(comb(n, 34), Q**34) < F(2, q)
    print(
        n,
        t,
        mu,
        k0,
        A,
        rho,
        s,
        wp,
        'i0',
        i0,
        'L',
        L,
        'bits %.2f %.2f %.3f' % (down(lg(e1), 2), down(lg(e6), 2), down(lg(F(A - 1, n) ** t), 3)),
    )
