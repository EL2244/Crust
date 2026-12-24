#!/usr/bin/env python3
"""opening_bytes.py: opening size of the polynomial commitment for an array of W = 414*211 symbols of 32 bits at rate 1/557, 108 bits from queries.
Bytes = clear messages + t*(column + 32*(depth of a stratum + 1)). K has 64 bits, F has 128 bits, and eps_1 <= 2^-128."""
from math import lgamma, log, log2, ceil
lb = lambda a, c: (lgamma(a + 1) - lgamma(c + 1) - lgamma(a - c + 1)) / log(2)
W, R = 414 * 211, 230685 / 414
def q(k, n, Th): t = ceil(108 / log2(n / Th)); return t, t * (4 * ceil(W / k) + 32 * (ceil(log2(n / t)) + 1))
def second(k): return [(mu, 16 * (k // mu) + 4 * (k + 3 * mu), k + 3 * mu) for mu in range(1, k + 1) if k % mu == 0]
def multipliers(k, pw=0, f=2):
    n = round(R * k); best = None; lw = log2(ceil(W / k))
    for r in range(1, k):
        A = max(k + 2 * r + 1, k + f * r)
        e = lambda A: lb(n, k + 2 * r + 1) - lb(A - r - 1, k + r) - 64 * (r + 1) + (lw * (r + 1) if pw else lw)
        if e(3 * k) > -128: continue
        while e(A) > -128: A += 1
        for mu, b, k2 in second(k):
            t, c = q(k, n, max(A, k2 + r) - 1); x = (8 * (k + r) + b + c, k, r, A, mu, t)
            best = min(best or x, x)
        if A == max(k + 2 * r + 1, k + f * r): break
    return best
def scalar(k):
    n = round(R * k); best = None
    for A in range(k + 1, 6 * k):
        s = ceil((lb(n, k + 1) - lb(A - 1, k) + 128) / 64)
        for mu, b, k2 in second(k):
            t, c = q(k, n, max(A, k2) - 1); x = (8 * k * s + b + c, k, s, A, mu, t); best = min(best or x, x)
    return best
def johnson(k): n = round(R * k); t, c = q(k, n, ceil((k * n) ** .5)); return (16 * k + c, k, t)
def johnson_two(k, k1):
    """The combined row is committed in turn, as rows of k1 elements of F on the same n points. No list or gap loss is charged."""
    n = round(R * k); t, c = q(k, n, ceil((k * n) ** .5)); t1 = ceil(108 / log2(n / ceil((k1 * n) ** .5)))
    return (c + t1 * (16 * ceil(k / k1) + 32 * (ceil(log2(n / t1)) + 1)) + 16 * k1, k, t, k1, t1)
def johnson_gap(k, t, bits):
    """One clear row over a field of the given bits, with t queries. The last entry is -log2 of the error of the combining round,
    by the bound (8/3) n (m + 1/2)^3 / rate on bad challenges of Dao, Kominers and Thaler, ePrint 2026/2056, Theorem 5.12."""
    n = round(R * k); rate = (k - 1) / n; gap = 2 ** (-108 / t) - rate ** .5; assert gap > 0
    m = max(ceil(rate ** .5 / (2 * gap)), 3)
    return (bits // 8 * k + t * (4 * ceil(W / k) + 32 * (ceil(log2(n / t)) + 1)), k, t, round(bits - log2(8 / 3 * n * (m + .5) ** 3 / rate), 1))
def show(name, fields, x): print(name + ':', x[0], 'bytes;', ', '.join(f'{a}={b}' for a, b in zip(fields.split(), x[1:])))
show('k=414, field block', 'r A mu t', (4080 + 368 + 1872 + q(414, 230685, 606)[1], 96, 607, 18, q(414, 230685, 606)[0]))
show('k=414, powers on k+3r points', 'r A mu t', (4152 + 368 + 1872 + q(414, 230685, 728)[1], 105, 729, 18, q(414, 230685, 728)[0]))
show('k=414, Johnson', 'k t', johnson(414))
show('k=414, scalars, at the A that gives the fewest bytes', 'k responses A mu t', scalar(414))
show('best k, field block', 'k r A mu t', min(multipliers(k) for k in range(200, 900, 12)))
show('best k, powers on k+3r points', 'k r A mu t', min(multipliers(k, 1, 3) for k in range(200, 900, 12)))
show('best k, scalars', 'k responses A mu t', min(scalar(k) for k in range(40, 260, 2)))
show('best k, Johnson, one level, no list or gap loss', 'k t', min(johnson(k) for k in range(100, 1500)))
show('best k, Johnson, two levels, no list or gap loss', 'k t k1 t1', min(johnson_two(k, k1) for k in range(1000, 8000, 4) for k1 in range(50, 500)))
for bits, t in ((192, 24), (160, 24), (160, 25)):
    show(f'best k, Johnson, one level, with the gap loss, {bits}-bit field, {t} columns', 'k t round_bits', min(johnson_gap(k, t, bits) for k in range(100, 1500)))
print('bytes of challenge: uniform (r=96)', 211 * 97 * 8, '; powers (r=105)', 2 * 106 * 8)
