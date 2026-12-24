#!/usr/bin/env python3
# Round errors (exact rationals), integer certificates for Lemma 5 at degrees 1 and m+31, the bounds of Theorems 2 to 4,
# and sizes.
from fractions import Fraction as Fr
from math import isqrt, log2, ceil, exp
import os, re

q = 2**192


def lg(x):
    x = Fr(x)
    s = x.numerator.bit_length() - x.denominator.bit_length()
    return -(s + log2(float(x / Fr(2) ** s)))


def ok(n, D, A, l, m, b, H):  # direct sums
    return sum(max(m * A - D * j, 0) * max(H + 1 - l * j, 0) for j in range(b + 1)) > n * sum(
        (m - k) * max(H + 1 - l * k, 0) for k in range(m)
    )


def bound(n, D, A, l, b, H):
    return ((A - D) * ((2 * b - 1) * H + l * (n - D - 1) * b) + (n - D) * (l * b + H * (1 + 4 * D * b))) // (A - D)


def cert(n, D, A, l):
    f = lambda m: (lambda c, B: (B + 1) * c - D * B * (B + 1) // 2 - n * m * (m + 1) // 2)(m * A, (m * A - 1) // D)
    hi = 1
    while f(hi) <= 0:
        hi += 1
    best = None
    for fr in range(100, 260, 2):
        m = max(hi, hi * fr // 100)
        c = m * A
        b = (c - 1) // D
        s0 = (b + 1) * c - D * b * (b + 1) // 2
        s1 = c * b * (b + 1) // 2 - D * b * (b + 1) * (2 * b + 1) // 6
        e0 = n * m * (m + 1) // 2
        e1 = n * (m - 1) * m * (m + 1) // 6
        if s0 <= e0:
            continue
        H = max(l * b, l * m, l * (s1 - e1) // (s0 - e0))
        E = bound(n, D, A, l, b, H)
        if not best or E < best[0]:
            best = (E, m, b, H)
    assert ok(n, D, A, l, *best[1:])
    return best


def Ht(d):
    z, h = 1 << d, 0
    while z > 1:
        z = (z + 2) // 3
        h += 1
    return h


lv = [(0, 8, 218, 18), (4, 8, 222, 13), (4, 7, 87, 12), (4, 6, 48, 12)]
m0 = 19
P = []
mm = m0
for l, (k, d, t, g) in enumerate(lv):
    mm -= k
    ml = mm - 4 if l == 0 else mm
    N = 108 << (ml - 7)
    n = t << d
    D = N - 1
    A = isqrt(n * D) + 1
    while Fr(A, n) ** t / 2**g <= Fr(1, 2**128):
        A += 1
    P.append(dict(n=n, D=D, A=A, L=n * (A - D) // (A * A - n * D), c=cert(n, D, A, 1), m=ml, len=108 << (mm + k - 7)))
for l, (k, d, t, g) in enumerate(lv):
    x = P[l]
    E, a, b, h = x['c']
    assert x['D'] * b <= a * x['A'] and h >= max(a, b)
    qe = (
        Fr(x['A'] - 1, x['n']) ** t + Fr(((16 if l == 0 else 1) * t + 1) * (P[l + 1]['L'] if l + 1 < len(lv) else 1), q)
    ) / 2**g
    assert qe <= Fr(1, 2**128)
    print(
        'level',
        l,
        't',
        t,
        'd',
        d,
        'g',
        g,
        x,
        'log2B',
        round(log2(E), 2),
        'query',
        round(lg(qe), 4),
        'fold',
        round(lg(Fr((16 if l == 0 else 1) * E + 3 * x['L'], q)), 2),
        'zeta',
        round(lg(Fr(x['L'] * (x['L'] - 1) // 2 * (x['len'] - 1), q)), 2) if l else 'none',
    )
p = P[0]
L0 = p['L']
for m in (32, 64, 128, 256, 512, 1024):
    c = cert(p['n'], p['D'], p['A'], m + 31)
    assert p['D'] * c[2] <= c[1] * p['A'] and c[3] >= (m + 31) * max(c[1:3])
    print(
        'm',
        m,
        'cert',
        c[1:],
        'log2B',
        round(log2(c[0]), 2),
        'r bits (B=1024)',
        round(lg(Fr(16 * c[0] + 1024 * (2 * m + 31) * L0, q)), 2),
    )
print(
    'step 1 bits at B*Ngl=2^30',
    round(lg(Fr(2**30 * L0, q)), 2),
    'xi',
    round(lg(Fr(10 * L0, q)), 2),
    'alpha',
    round(lg(Fr(5 * L0, q)), 2),
)


def root(f):  # log2 of the Q at which f(Q) = 1
    lo, hi = 0.0, 256.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2**mid) < 1 else (lo, mid)
    return round(lo, 2)


print(
    'Theorem 2 reaches 1 at log2 Q: classical',
    root(lambda Q: Q * 2.0**-128 + Q * Q * 2.0**-257),
    'quantum',
    root(lambda Q: 10 * Q * Q * (2.0**-128 + Q * 2.0**-256)),
)
rob = Fr(2**96 + 2**64 + 19, q) + 4 * Fr(exp(-256))
assert 2**-96 < rob and lg(rob) > 95.9
print('Theorem 4: r not of degree 12, a zero plain challenge or no nonce: just above 2^-96, below 2^-95.9')
miss = Fr(2**96 + 2**64, q)
assert lg(2**30 * rob) > 65.9 and lg(miss) > 95.9
print(
    'the same in bits, rounded down: over 2^30 sessions',
    int(10 * lg(2**30 * rob)) / 10,
    '| with two candidates for r: both miss',
    int(10 * lg(miss**2)) / 10,
    'all three failures',
    int(10 * lg(miss**2 + Fr(19, q) + 4 * Fr(exp(-256)))) / 10,
)
print('key search, 2^128 trials on 2^30 keys of 256 bits: bits', round(lg(Fr(2**128 * 2**30, 2**256)), 1))
print(
    'two folds fail to determine 128 lane bits: bits',
    round(lg(Fr((2**128 - 1) * 139, q - 2**96 - 2**64)), 1),
    '| exposure at k=2, f=1/3: redrawing',
    round(1 / 5, 3),
    'one draw',
    round(1 / 9, 3),
)


def size(m, B, k):
    kap = B.bit_length() - 6
    b = kap + 5
    msgs = (
        [(32 + (B - 1) * m + 32 * k + 24, 11), (32 + B // 8, b), (24 * (2 * m + 11), 1), (B // 8, b + 1), (24 + 72, 1)]
        + [(72, 1)] * (b - 1)
        + [(96 + 72, 1)]
        + [(72, 1)] * 13
        + [(48, 1), (48, 2)]
    )
    calls = sum(ceil(x / 64) + s - 1 for x, s in msgs)
    by = sum(x for x, s in msgs) - (B - 1) * m
    for l, (kk, d, t, g) in enumerate(lv):
        if l == 0:
            leaves = [(2 * (m + 192) << kap, 32)] * k + [(2 * (m + 32), 0)]
        else:
            leaves = [(24 << kk, 0)]
        for lf, s in leaves:
            calls += t * (lf // 64 + Ht(d)) + (t + 1) // 2
            by += t * (lf + s + 64 * Ht(d))
        if l == 0:
            c0, b0 = sum(t * lf // 64 for lf, s in leaves), sum(t * lf for lf, s in leaves)
        calls += ceil(t / (4 * (64 // d)))
        if l + 1 < len(lv):
            calls += 2 + lv[l + 1][0]
            by += 64 + 48 * lv[l + 1][0]
        else:
            nf = P[l]['D'] + 1
            calls += ceil((24 * nf + 8) / 64) + P[l]['m']
            by += 24 * nf + 8 + 48 * P[l]['m']
    return calls, by, c0, b0


print('largest n0*L_lf, bits', round(log2(55808 * (32 * (1024 + 192) // 32)), 1))
for m, B, k in (
    (64, 1024, 2),
    (128, 512, 2),
    (256, 512, 2),
    (512, 256, 2),
    (1024, 128, 2),
    (128, 64, 2),
    (128, 512, 3),
    (128, 512, 1),
):
    c, b, c0, b0 = size(m, B, k)
    L = (2 * (m + 192) << (B.bit_length() - 6)) // 64
    print(
        m,
        B,
        k,
        'calls',
        c,
        round(c / (B - 1), 1),
        'bytes',
        b,
        round(b / (B - 1)),
        'column share',
        round(b0 / b, 2),
        'column Mbit',
        round(b0 * 8 / 1e6, 1),
        'correction',
        1600 * m + 1560 * (m + 32),
        'one-trip',
        1600 * m + 24 * (m + 32),
        'to lead per statement',
        round(
            ((B - 1) * 24 * (m + 33) + 24 * (2 * m + 12) + 24 * B * (13312 + 128) + 218 * (L * 64 + 32 + 384 + 32) + 56)
            / (B - 1)
        ),
        'tables GB',
        round(B * 1664 * (m + 192) / 1e9, 2),
        'helpers GB',
        round(B * 1560 * (m + 32) / 1e9, 2),
        'folds GB',
        round(B * 24 * 13312 / 1e9, 2),
    )
# the prototype's proofs have exactly these lengths and calls
f = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bench.out')
found = re.findall(r'm (\d+) B (\d+) k (\d+).*?proof (\d+) .*?verifier (\d+)', open(f).read())
assert len(found) == 10  # the classes of run.sh
for m, B, k, b, c in found:
    assert size(int(m), int(B), int(k))[:2] == (int(c), int(b))
print('sizes agree with bench.out')
