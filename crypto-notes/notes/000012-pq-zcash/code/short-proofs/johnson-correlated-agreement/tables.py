#!/usr/bin/env python3
# Exact table entries and tests of the closed-form certificate. Reads budget.out.
from fractions import Fraction as Fr
from math import isqrt, log2, sqrt, ceil
import random, ast, budget as Bd

lg = lambda x: -Bd.lg(x)
p = lambda v: max(v, 0)


def ok(n, D, A, m, B, H, l=1):
    return sum(p(m * A - D * j) * p(H + 1 - l * j) for j in range(B + 1)) > n * sum(
        (m - k) * p(H + 1 - l * k) for k in range(m)
    )


E = lambda n, D, A, B, H, l=1: (2 * B - 1) * H + Fr(n - D, A - D) * (l * B + H * (1 + 4 * D * B)) + l * (n - D - 1) * B


def Ecited(n, D, A, B, H, L):  # uniform sharper count, after 2026/2056, l=1
    return (
        (2 * B - 1) * H
        + Fr(n - L + 1, A - L + 1) * (B + H * (1 + (2 * D - 1) * (2 * B - 1) + 2 * p(B - 2 * D - 1)))
        + (n - L) * B
    )


ce = lambda a, b: -(-a // b)


def csq(a, b):
    r = isqrt(a // b)
    return r if r * r * b >= a else r + 1


def closed(n, D, A, l=1):
    m = 3
    while 4 * m * m * A * A < n * D * (2 * m + 1) ** 2:
        m += 1
    return m, csq(n * (2 * m + 1) ** 2, 4 * D) - 1, ce(l * (2 * m + 1) ** 2 * n, 12 * D) - 1


Lst = lambda n, D, A: n * (A - D) // (A * A - n * D)


def maxA(n, D, t, bits, extra=0):
    A = isqrt(n * D) + 1
    assert Fr(A - 1, n) ** t + extra <= Fr(1, 2**bits)
    while Fr(A, n) ** t + extra <= Fr(1, 2**bits):
        A += 1
    return A


def tq(n, A, bits):
    t = 1
    while Fr(A - 1, n) ** t > Fr(1, 2**bits):
        t += 1
    return t


def e5(n, D, A, s=2):
    "exponent-5 numerator at agreement A and ratio (D+s)/n, after 2026/680 (floating point); s=0 is the ratio of the closed form"
    r = (D + s) / n
    eta = A / n - sqrt(r)
    if eta <= 0:
        return None
    m = max(3, int(sqrt(r) / (2 * eta)) + 1)
    return m, log2((2 * (m + 0.5) ** 5 + 3 * (m + 0.5) * (1 - A / n) * r) / (3 * r**1.5) * n + (m + 0.5) / sqrt(r))


rows = [
    (196608, 8191, 48, 18, 192, 128),
    (114688, 511, 28, 19, 192, 128),
    (417792, 16383, 102, 18, 320, 256),
    (139264, 1023, 68, 16, 320, 256),
]
As = [maxA(n, D, t, lam - g) for n, D, t, g, lq, lam in rows]
for i, (n, D, t, g, lq, lam) in enumerate(rows):
    Ln = Lst(rows[i + 1][0], rows[i + 1][1], As[i + 1]) if i % 2 == 0 else 1
    assert maxA(n, D, t, lam - g, Fr((t + 1) * Ln, 2**lq)) == As[i]
    print(
        'row n,D,t,g',
        n,
        D,
        t,
        g,
        'sqrt(nD) %.2f' % sqrt(n * D),
        't at least A',
        tq(n, isqrt(n * D) + 1, lam - g),
        'unique',
        tq(n, (n + D + 1) // 2 + ((n + D + 1) % 2), lam - g),
        'log2 n %.2f' % log2(n),
        'query bits with one opening fewer, at least A %.2f' % (g - (t - 1) * log2(isqrt(n * D) / n)),
    )
    for nm, A, tt in (
        ('largest', As[i], t),
        ('small', csq(n * D * 8193**2, 4 * 4096**2), t),
        ('t+1', maxA(n, D, t + 1, lam - g), t + 1),
    ):
        e, m, B, H = Bd.cert(n, D, A)
        assert ok(n, D, A, m, B, H)
        Ev = E(n, D, A, B, H)
        L = Lst(n, D, A)
        mc = closed(n, D, A)[0]
        best = min(Ecited(n, D, A, B, H, x) for x in (D + 1, D + 2, D + 10, (D + A) // 2, A))
        assert best == Ecited(n, D, A, B, H, D + 1)
        print(
            '  ',
            nm,
            'A',
            A,
            'mBH',
            m,
            B,
            H,
            'lgE %.2f' % lg(Ev),
            'E/q %.2f' % (lq - lg(Ev)),
            'field bits',
            ceil(lam + lg(Ev)),
            'query %.4f' % (g - tt * log2((A - 1) / n)),
            'L',
            L,
            'closed %.2f m %d' % (lg(Fr(n * n * (2 * mc + 1) ** 3, 3 * D)), mc),
            'exp5 m %d %.2f' % e5(n, D, A) if e5(n, D, A) else 'exp5 n/a',
            'cited rel gain %.1e' % float(1 - best / Ev),
            '(H+B)/E %.1e' % float((H + B) / Ev),
            'lower %.2f' % log2(n - A + 1),
            '2^31 L %.2f' % (31 + log2(L)),
            'ood %.2f' % (log2(L * (L - 1) // 2 * rows[i - 1][1]) if i % 2 else 0),
        )
    print('   exp5 at the ratio D/n of the closed form, largest A: m %d %.2f' % e5(n, D, As[i], 0))
    A = isqrt(n * (D + 2)) + 1
    while e5(n, D, A)[1] > lq - lam:
        A += 1
    print(
        '   exp5 least A',
        A,
        'm',
        e5(n, D, A)[0],
        't',
        tq(n, A, lam - g),
        'query at t %.3f' % (g - t * log2((A - 1) / n)),
    )
c = 0
for n in range(3, 50):
    for D in range(1, n - 1):
        for A in range(D + 1, n + 1):
            if A * A > n * D:
                for l in (1, 2, 7, 122):
                    m, B, H = closed(n, D, A, l)
                    if m < 400:
                        assert ok(n, D, A, m, B, H, l) and E(n, D, A, B, H, l) < l * Fr(n * n * (2 * m + 1) ** 3, 3 * D)
                        c += 1
random.seed(1)
for _ in range(3000):
    n = random.randrange(3, 1 << 20)
    D = random.randrange(max(1, n >> 10), n - 1)
    m = random.randrange(3, 200)
    l = random.randrange(1, 200)
    A = csq(n * D * (2 * m + 1) ** 2, 4 * m * m)
    if A > n:
        continue
    B, H = csq(n * (2 * m + 1) ** 2, 4 * D) - 1, ce(l * (2 * m + 1) ** 2 * n, 12 * D) - 1
    assert ok(n, D, A, m, B, H, l) and E(n, D, A, B, H, l) < l * Fr(n * n * (2 * m + 1) ** 3, 3 * D)
    c += 1
print('closed form checked on', c, 'parameter sets')
v = []
for s in open('budget.out'):
    if 'certificate' in s:
        for n, D, A, (e, m, B, H) in ast.literal_eval(s[s.index('[(') :]):
            assert ok(n, D, A, m, B, H)
            v.append(log2(e + H + B))
print(len(v), 'levels, log2 bound from %.1f to %.1f' % (min(v), max(v)))
