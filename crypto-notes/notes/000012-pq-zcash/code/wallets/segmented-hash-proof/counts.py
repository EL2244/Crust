#!/usr/bin/env python3
# Reads shapes.out and split.out: certificates by direct sums, list sizes, round errors, counts.
import ast, re
from fractions import Fraction as Fr
from math import log2, ceil, sqrt

q = 2**192


def lg(x):
    x = Fr(x)
    s = x.numerator.bit_length() - x.denominator.bit_length()
    return -(s + log2(float(x / Fr(2) ** s)))


def thm3_quantum(Q, n, N=2**40, l=320):
    return 4 * (Q + sqrt(Q)) * sqrt(N / 2**l) + n * N**2 / 2**l


def reaches_one(f):
    lo, hi = 0.0, 256.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2**mid) < 1 else (lo, mid)
    return lo


L = open('shapes.out').read().split('\n')
for i in range(0, 18, 3):
    a = list(map(int, L[i].split()[0].split(',')))
    P = ast.literal_eval(L[i + 1].strip()[2:])
    nu = a[0] - 1
    nf = a[6]
    (_, d0, t0, g0), (k1, d1, t1, g1) = a[7:11], a[11:15]
    assert (
        P[0][0] == t0 << d0
        and P[1][0] == t1 << d1
        and P[0][1] == (nf << k1) - 1
        and P[1][1] == nf - 1
        and nf <= 2 ** (nu + 3 - k1)
        and t0 <= 63
    )
    Ls = []
    Bs = []
    for n, D, A, l, (B, m, b, h) in P:
        assert A * A > n * D and D * b <= m * A and h >= max(b, m)
        assert sum((m * A - D * j) * (h + 1 - j) for j in range(b + 1)) > n * sum(
            (m - j) * (h + 1 - j) for j in range(m)
        )
        Ls.append(n * (A - D) // (A * A - n * D))
        Bs.append(Fr(int(2 * b * h + Fr(n - D, A - D) * (b + h * (1 + 4 * D * b)) + (n - D) * b) * q, q - 1))
    e = [
        3 * 2 ** (nu + 3) * Ls[0],
        126 * Ls[0],
        9 * Ls[0],
        2**31 * Ls[0],
        Bs[0] + 2 * Ls[0],
        Bs[1] + 2 * Ls[1],
        Ls[1] * (Ls[1] - 1) // 2 * P[0][1],
    ]
    e = [Fr(x) / q for x in e] + [
        (Fr(P[0][2] - 1, P[0][0]) ** t0 + Fr((t0 + 1) * Ls[1], q)) / 2**g0,
        (Fr(P[1][2] - 1, P[1][0]) ** t1 + Fr(t1 + 1, q)) / 2**g1,
    ]
    n, N = P[0][0], P[0][1] + 1
    sh = 24 * (63 + 2 * (nu + 8) + 5 + 12 + 28 + 1 + 64 + 12 + 2)
    up = 32 * n + 24 * N + 224 * t0 + sh
    pc = 2 * (d0 // 3) + d0 % 3
    pb = 120 * (d0 // 3) + 32 * (d0 % 3)
    print(
        a[6],
        'bits %.2f' % min(map(lg, e)),
        'pads',
        137 + 2 * nu,
        'up',
        up,
        's at 20 Mbit/s %.1f' % (up * 8 / 2e7),
        'hide %.1f' % ((log2(n) - 255) / 2),
        'Theorem 3 at Q=2^128, N=2^40 %.1f' % (log2(2 * 2**128 + n * 2**40) + 40 - 320),
        'quantum at Q=2^64 %.1f' % log2(thm3_quantum(2**64, n)),
        'reaches 1 at %.1f' % reaches_one(lambda Q: thm3_quantum(Q, n)),
        'true random bytes of A',
        64 * n + 8 * (39 + 4 + 25 * 256) + 24 * N,
        'salted B +calls',
        t0 + ceil(82 / 8) - ceil(47 / 8),
        '+bytes',
        8 * (8 * t0 + 35),
        'own tree +calls',
        t0 * pc + ceil((4 * t0 - 4) / 8) + ceil(78 / 8) - ceil(47 / 8),
        '+bytes',
        t0 * (pb + 64) + 8 * 31,
        'up',
        24 * N + t0 * (288 + pb) + sh + 8 * 39,
    )
# 2 Adv_prf for one random oracle with U keys of 256 bits (Section B.4), and the oracle term for E_B (Section D)
N = 2**40
U = 2 * N
print(
    '2 Adv_prf at N=2^40, U=2N: 2^128 classical queries %.1f' % -lg(2 * (Fr(2**128 * U, 2**256) + Fr(U * U, 2**257))),
    '2^64 quantum queries %.1f' % -lg(2 * (Fr(4 * 2**128, 2**256 // U) + Fr(U * U, 2**257))),
)
print('(Q+2N)N/2^256 at Q=2^128, N=2^40 %.1f' % -lg(Fr((2**128 + 2 * N) * N, 2**256)))
# calls of the halves (split.out) against the unsplit circuit, and against that circuit with one signature check
leaf = open('../../systems/registry-specification/leaf_counts.out').read()
un = {(s, c): int(n) for s, c, n in re.findall(r'(?m)^(S|L) (\(\d+,\d+\)): calls (\d+)', leaf)}
one = {
    (s, c): int(n) for s, c, n in re.findall(r'(?m)^(S|L) (\(\d+,\d+\)) with one signature check: calls (\d+)', leaf)
}
for s, c, a, b in re.findall(
    r'(S|L) (\(\d+,\d+\)).* A Count { hash: (\d+).* B Count { hash: (\d+)', open('split.out').read()
):
    u = un[s, c]
    t = int(a) + int(b)
    print(
        s,
        c,
        'circuit calls: split',
        a,
        '+',
        b,
        '=',
        t,
        'unsplit',
        u,
        'extra',
        t - u,
        *(('; one check', one[s, c], 'extra', t - one[s, c]) if (s, c) in one else ()),
    )
# bytes of a part on chain, from the field table and the log of the specification (its Sections 5 and 10)
part = lambda s, w: 3 + 10 + 48 * w + 1 + (20 + 8 * s + 65 * (w - 1)) + 35 + 48 * s
print('part bytes', part(2, 2), part(2, 4), part(4, 4), 'two linked (2,2)', 2 * part(2, 2) + 32)
print('pads for four holders at nu=9', 63 + 2 * (9 + 8) + (3 + 2 * 4) + 6 * 4 + 28 + 1 + 2 * (4 + 2))
