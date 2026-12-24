#!/usr/bin/env python3
"""Multiplication modulo p = 2^521 - 1 by a floating-point transform over t^24 = 2, with rounding.   transform.py > out/transform.txt

Every operation is one fused multiply-add on doubles, computed in exact fractions and rounded once to nearest.
The program counts the operations of each part, compares the results with integer multiplication, and reports
the largest distance of a column from its integer value before rounding, for several kinds of digits.
"""
import random
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 60
p, K, ops = 2**521 - 1, 1.5 * 2**30, 0
S, R, Q = (F(Decimal(2) ** (Decimal(1) / n)) for n in (2, 4, 8))
s, r, q = map(float, (S, R, Q))
bit = lambda pos: -(-521 * pos // 24)
WIDTH = [bit(7 * k % 24 + 1) - bit(7 * k % 24) for k in range(24)]          # digit k has weight t^k = 2^(152 k mod 521)
value = lambda d: sum(int(x * 2**22) << 152 * k % 521 for k, x in enumerate(d)) % p


def fma(a, b, c=0.0):
    global ops
    ops += 1
    return float(F(a) * F(b) + F(c))


def fly(x, y, c): return [fma(v, c, u) for u, v in zip(x, y)], [fma(v, -c, u) for u, v in zip(x, y)]


def forward(a):
    P, M = fly(a[:12], a[12:], s)
    PP, PM = fly(P[:6], P[6:], r)
    dp, dm = fly(M[3:6], M[9:], r)
    (u1, u2), (v1, v2) = fly(M[:3], dm, float(Q / S)), fly(M[6:9], dp, float(Q / S / R))
    return fly(PP[:3], PP[3:], q), [(PM[:3], PM[3:]), (u1, v1), (u2, v2)]


def prepare(b):
    """the five entries of each 3 x 3 Toeplitz matrix; for u + j v with j^2 = -k, the three forms u, u + k v, v - u"""
    real, rings = b
    out = []
    for n, (u, v) in enumerate(rings):
        g = float(Q / S) * (3 - 2 * n)
        wrap = [(fma(v[i], -r), u[i]) if n == 0 else (fma(fma(v[i], -r, u[i]), g), fma(fma(u[i], float(1 / R), v[i]), g)) for i in (1, 2)]
        out.append([(x, fma(y, s if n else r, x), fma(x, -1.0, y)) for x, y in wrap + list(zip(u, v))])
    return [[fma(x[1], c), fma(x[2], c)] + x for x, c in zip(real, (q, -q))], out


def dot(x, y, c=0.0):
    for u, v in zip(x, y): c = fma(u, v, c)
    return c


def leaves(a, b):
    row = lambda t, k: [t[2 + k - i] for i in range(3)]
    out = []
    for (u, v), t in zip(a[1], b[1]):
        w = [fma(x, 1.0, y) for x, y in zip(u, v)]
        m = [dot(w, [e[0] for e in row(t, k)]) for k in range(3)]
        out.append(([dot(v, [-e[1] for e in row(t, k)], m[k]) for k in range(3)], [dot(u, [e[2] for e in row(t, k)], m[k]) for k in range(3)]))
    return [[dot(x, row(t, k)) for k in range(3)] for x, t in zip(a[0], b[0])], out


SP = [4 * x * y for x in (1, R) for y in (1, Q) for _ in range(3)]          # the scales that the inverse leaves on P, M and the columns
SM = [y for y in (2, 4 * Q / S, 2, 4 * Q * R / S) for _ in range(3)]
SIGMA = [float(2**22 / (2 * x * y)) for x in (1, S) for y in SP]


def inverse(c):
    (r0, r1), ((u0, v0), (u1, v1), (u2, v2)) = c
    lo, hi = fly(r0, r1, 1.0)
    (p0, p6), (p3, p9) = fly(lo, u0, 2.0), fly(hi, v0, float(2 * Q))
    (m0, dm), (m6, dp) = fly(u1, u2, 1.0), fly(v1, v2, 1.0)
    m3, m9 = fly(dm, dp, r)
    pairs = [fly([x], [y], float(a / b) * (-1 if i >= 9 else 1)) for i, (x, y, a, b) in enumerate(zip(p0 + p3 + p6 + p9, m0 + m3 + m6 + m9, SP, SM))]
    return [x[0][0] for x in pairs] + [x[1][0] for x in pairs]


def carry(c):
    global ops
    d, (k22, k23) = [0.0] * 24, (7 * 22 % 24, 7 * 23 % 24)
    h = fma(fma(c[k23], SIGMA[k23], fma(c[k22], SIGMA[k22] / 2**WIDTH[k22])), 2.0**-21, K)
    last = fma(h, 1.0, K / 2**21 - K)
    for pos in range(23):
        k = 7 * pos % 24
        z, g = fma(c[k], SIGMA[k], h), 2**(22 - WIDTH[k])
        d[k] = z - round(z * g) / g; ops += 1                               # vreducepd
        h = fma(z, 2.0**-WIDTH[k], K * (1 - 2.0**-WIDTH[k]))
    d[k23] = fma(last, -2.0**21, fma(c[k23], SIGMA[k23], h))
    return d


def counted(f, *x):
    before = ops
    return f(*x), ops - before


def multiply(a, b):
    """the digits of the product, the operations by part, the largest error of a column"""
    (fa, n1), fb = counted(forward, a), forward(b)
    t, n2 = counted(prepare, fb); l, n3 = counted(leaves, fa, t); c, n4 = counted(inverse, l); d, n5 = counted(carry, c)
    exact = [sum(F(a[i]) * F(b[k - i]) * (2 if i > k else 1) for i in range(24)) * 2**44 for k in range(24)]
    return d, (n1, n2, n3, n4, n5), max(abs(F(c[k]) * F(SIGMA[k]) * 2**22 - exact[k]) for k in range(24))


random.seed(521)
assert pow(2, 152 * 24, p) == 2 and all(152 * k % 521 == bit(7 * k % 24) for k in range(24))
top = [2**(w - 1) for w in WIDTH]
print('widths', {w: WIDTH.count(w) for w in set(WIDTH)})
print('largest column, in units of 2^47: %.3f' % (max(sum(top[i] * top[k - i] * (2 if i > k else 1) for i in range(24)) for k in range(24)) / 2**47))
n = multiply([0.0] * 24, [0.0] * 24)[1]
print('operations: forward %d, stored forms of b %d, leaf products %d, inverse %d, rounding and carry %d' % n)
print('multiplication: both operands new %d, one new transform %d, b stored %d, no new transform and b stored %d' % (sum(n) + n[0], sum(n), sum(n) - n[1], sum(n[2:])))
KINDS = dict(uniform=lambda m: random.randint(-m, m), large=lambda m: random.choice((-1, 1)) * (m - random.randrange(64)), positive=lambda m: m - random.randrange(64))
for units in (1, 2, 3, 4):
    for kind, draw in KINDS.items():
        worst = wrong = 0
        for _ in range(500):
            a, b = ([draw(u * m) / 2**22 for m in top] for u in (units, 1))
            d, _, e = multiply(a, b)
            worst, wrong = max(worst, e), wrong + (value(d) != value(a) * value(b) % p)
        print('digits of %d x 1 units, %s: 500 products, %d wrong, largest error %.3f' % (units, kind, wrong, worst))
