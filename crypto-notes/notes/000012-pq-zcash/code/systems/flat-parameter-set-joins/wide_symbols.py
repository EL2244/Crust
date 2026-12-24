# The random-modulus test over GF(2^32), c = 4: exact parameters at set A's round errors; (bytes, hash calls, encoded
# MB) at K = 128, 256, 512; then the classical bound. The README explains the labels.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_set import *
from fractions import Fraction as F


def nb(x):
    s = x.denominator.bit_length() - x.numerator.bit_length() + 60
    return s - log2((x.numerator << s) // x.denominator if s > 0 else x.numerator // (x.denominator << -s))


Q = 2**32
q = 2**128


def tup(n, t, mu, k0, dd=256, e7=111.5, e6=116):
    k = k0 * mu
    dl = 128 * mu
    d = k + dl
    A = int(n * 2 ** (-(e7 + 0.0001) / t)) + 1
    b = lambda v: F(comb(n, d + v), comb(A - v, d))
    assert comb(n, 8) * q <= 2 * Q**8
    rho = next(v for v in range(1, A - d - 6) if lC(n, d + v) - lC(A - v, d) - 32 * v < -e6 - 1.6)
    r = rho - 1
    i0 = A - d - r
    i4 = -(-i0 // 4) * 4
    left = F(1, 2**e6) - b(rho) / Q**rho - F(1, q) - F(max(k0 + 226, 128 + 128 * ((r + dl) // i4)), q - 2**64)
    assert left > 0 and i0 >= 8
    S = x = b(rho)
    for v in range(rho - 1, rho - 41, -1):
        x = x * F((d + v + 1) * (A - v - d), (n - d - v) * (A - v))
        S += x
    S += x * rho
    s = int(2 * nb(1 / S) / 128)
    while True:
        e1 = (F(dd, q) ** s + F(comb(d + dl + 2 * r + s - 1, s), q**s)) * (F(Q, Q - 1) * S / left) ** 2
        if e1 * 2**120 < 1.41:
            break
        s += 1
    D = k + 29
    print(
        n,
        'mu',
        mu,
        't',
        t,
        'k0',
        k0,
        'A',
        A,
        'rho',
        rho,
        'i0',
        i0,
        's',
        s,
        "eps' %.1f e1 %.1f e7 %.4f" % (nb(left), nb(e1), nb((1 + F(1, 2**19)) * F(A - 1, n) ** t)),
        'varpi %.1f' % (1 + A / ((A - D) // 2 + 1)),
        2 * s + t <= k,
    )
    return s


def body(K, mu, t, k0, s, n, sig, ct, pr=23, sy=4, c=4):
    rb = K // 32
    cells = ceil((rb * pr / 32 + sig) * 1024 / mu / sy) * sy
    ms = [64, 32, 4 * (rb + sig) + 1]
    c0 = 32 + sy * (ceil(2176 / (8 * sy * (mu - 1))) + 1 + c)
    lv = 11
    st = n // 2048
    m = (
        [32 + 1088 + ct + 64 * st, 16 * s]
        + [16 * (5 * x - 4) for x in ms]
        + [16 * k0 + 16 * sum(x - 1 for x in ms), sy * (k0 + 128) * mu]
    )
    return (
        sum(m) - 64 * t + 28 + t * (c0 + cells + 64 * lv),
        sum((y + 32 + 64 * (j > 0)) // 136 + 1 for j, y in enumerate(m))
        + t * (ceil(c0 / 128) + ceil(cells / 128) + lv)
        + 5
        + ceil(t / 8),
        round(n * (c0 + cells) / 1e6),
    )


for n, e, R in ((110592, 111.5, ((4, 30), (8, 41))), (131072, 111.5, ((4, 29), (8, 37)))):
    for mu, t in R:
        k0 = 1604 + ceil(2 * t / mu)
        s = tup(n, t, mu, k0, e7=e)
        print(
            '   S0',
            [body(K, mu, t, k0, s, n, 2, 18464) for K in (128, 256, 512)],
            '128f',
            [body(K, mu, t, k0, s, n, 13, 17152) for K in (128, 256, 512)],
        )
ep = [119.5, 125, 119.7, 120.7, 115.6, 116, 111.5]
ty = lambda A, k, l, D=97: dict(ep=ep, A=A, k=k + D - 97, l=l)
T17 = [ty(9123, 6476, 2**17, 29), ty(16232, 12912, 2**17, 29)]
for nm, T, b, om in (
    ('2^16', [ty(9493, 6496, 65536), ty(17685, 12960, 65536)], B7, 480),
    ('2^17, b_1 18', T17, B7, 480),
    ('2^17, b_1 19', T17, [19] + B7[1:], 480),
    ('110,592, b 19', [ty(8412, 6476, 110592, 29), ty(16791, 12920, 110592, 29)], [19] * 6 + [20], 480),
    ('110,592, b 19, cm 61', [ty(8412, 6476, 110592, 29), ty(16791, 12920, 110592, 29)], [19] * 6 + [20], 488),
    ('2^17, b 19, cm 61', T17, [19] * 6 + [20], 488),
):
    A = dict(ty=T, b=b, d=[472] * 7, K=[1] * 7, om=om, nb=512, kap=133, nm=255, sh=0, late=(0,))
    U = dict(A, d=[320] * 7, K=[3] * 7, sh=1, late=(1,))
    C = dict(U, d=[8 * v for v in [30] + [29] * 5 + [31]], K=[20] + [40] * 5 + [10], nb=496, kap=128, nf=256)
    print(
        nm,
        'A early',
        two(A),
        'P',
        rdg(A, 'P'),
        'C',
        rdg(A, 'C'),
        'U',
        two(U),
        'nodes at 62 B',
        two(dict(U, nb=496)),
        '29-31 B',
        two(C),
    )
