#!/usr/bin/env python3
"""The block sizes and bit counts of Section E.

A solver of expected time t succeeds with probability at most 2 sqrt(t/W). The bits are log2 T at Q = T
where the bound of Theorem 3 reaches the given error, at the best K."""
import os
import sys
from math import ceil, exp, lgamma, log, log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, delta, sis_rows

q, k = 2 ** 48 - 3663, 331776
FIELD = float(q) ** 3
ONE, ALL = (1, 1, 1), (8, 2, 8)


def block(rank, lg_norm):
    return next(b for b in range(50, 4000) if sis_rows(q, 2 ** lg_norm, b) >= 128 * rank)


def ternary(rows, width):
    """Block size for length sqrt(n) on some n coordinates, modulo about 2^32; such a vector need not be ternary."""
    best = max((log2(n) / 2 - rows * 32 / n) / n for n in range(rows, width + 1))
    return next(b for b in range(50, 4000) if log2(delta(b)) <= best)


def collision(r, n):
    """Generic cost of r inputs with one value of an ideal n-bit function."""
    return 2 ** (lgamma(r + 1) / log(2) / r + n * (r - 1) / r)


def chained(K):
    """An r-collision in the first call times a collision in the second, for the best r."""
    return min(collision(r, 256) + collision(ceil((K + 1) / r), 168) for r in range(1, 5))


def capped(K):
    return 1 / (1 / collision(K + 1, 168) + 1 / collision(2, 256))


def times(T, K, D, b, Q=None, slow=1):
    """Expected times of the extractor and of the solver. Decoding takes slow times the estimate, or uses elimination."""
    Q = Q or T
    nu = 6 * k * (K * D) ** 2
    t_dec = slow * (38 * K * D) ** 1.81 * 15 ** 2 * nu * log2(nu) ** 2 if slow else (120 * nu) ** 2.81
    gamma = 2 ** -14 * nu * Q * T + 2 * D * t_dec
    factor = 1 + 86 * K * b[0] + K * (1 + 7 * K) * b[1] + 17 * K * (1 + 5 * K) * b[2]
    return (T + (1 + 4 * K) * (1 + 5 * K) * b[2] * gamma + (284 + 1120 * K) * K * Q * T,
            T + factor * gamma + (3149 + 4858 * K) * K * Q * T)


def rest(Q, K, D):
    """Every term of the bound except 2p*."""
    kappa = Q * 2 ** -108 + 2 * Q * Q * 2 ** -216 + 4 * Q * Q * 2 ** -256
    link = (Q * Q * 2 ** -251 + Q * 2 ** -95.9 + (Q * 2 ** -98) ** 8 / 40320
            + (2 ** 18.8 * Q + 113 * Q * Q * 2 ** -112) / FIELD)
    uses = 56 * K * Q * (2 ** -129.5 + Q * 2 ** -112 / FIELD) + 2 ** -131.2 * K * Q
    read = D * exp(-3 * k * K * D / 128) + 2 ** -10 * Q * 6 * k * (K * D) ** 2 / FIELD
    return kappa + link + 2 * (uses + read)


def bits(D, b, error, h=chained, lattice=160, objects=1, witness=None, slow=1, honest=(0, 0)):
    """(log2 T, K), or None if the bound is vacuous at T = 1 for every K.

    honest holds the queries and the steps of the honest parties for one object; T then counts the attacker's only."""
    best = None
    for K in range(1, 161):
        W = 1 / (2 ** -lattice + 1 / h(K))

        def ok(x):
            Q, T = (2 ** x + objects * w for w in honest)
            ext, sol = times(T, K, D, b, Q, slow)
            found = 2 * sqrt(ext / 2 ** witness) if witness else 0
            return objects * (4 * sqrt(sol / W) + rest(Q, K, D)) + found <= error
        if ok(0):
            lo, hi = 0.0, 80.0
            for _ in range(24):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if ok(mid) else (lo, mid)
            best = max(best or (0, 0), (lo, K))
    return best


def show(r):
    return '%5.2f (K=%2d)' % r if r else '   vacuous  '


for name, rank, norm in (('A', 8, 30.0), ("A'", 3, 18.4), ('A_L', 11, 34.9)):
    b = block(rank, norm)
    print('%-3s rank %2d, norm 2^%.1f: block size %d, core-SVP 2^%.1f' % (name, rank, norm, b, core_svp(b)))
for name, rows, width in (('B_2', 64, 448 * 128), ('B_3', 32, 16 * 128)):
    b = ternary(rows, width)
    print('%-3s %d equations, length sqrt(n): block size %d, core-SVP 2^%.1f' % (name, rows, b, core_svp(b)))

COLUMNS = ((35, ONE), (1024, ONE), (1024, ALL), (2048, ALL))
print('\nbits: one leaf at D = 35 and 1024, all leaves at D = 1024 and 2048; largest log2 D for one, all')
for h in chained, capped:
    for lattice in 160, 160 - log2(5), 146, 186:
        for error in 0.5, 1:
            top = [max(e for e in range(21) if bits(2 ** e, b, error, h, lattice)) for b in (ONE, ALL)]
            print('%-7s W_L 2^%.1f error %.1f:' % (h.__name__, lattice, error),
                  *(show(bits(D, b, error, h, lattice)) for D, b in COLUMNS), top)

print('\nlog2 of the extractor time, and of all terms but 2p*, in the same columns (chained, 2^160)')
for error in 0.5, 1:
    found = [(D, b) + bits(D, b, error) for D, b in COLUMNS]
    print('error %.1f:' % error, *('%.1f' % log2(times(2 ** x, K, D, b)[0]) for D, b, x, K in found),
          '|', *('%.1f' % log2(rest(2 ** x, K, D)) for D, b, x, K in found))

print('\nwitness of hardness 2^128: adding the probability that the extractor finds one in its time')
for h in chained, capped:
    for error in 0.5, 1:
        print('%-7s error %.1f:' % (h.__name__, error), *(show(bits(D, b, error, h, witness=128)) for D, b in COLUMNS))

print('\nall leaves of L objects: largest log2 L, and the bits there')
for h in chained, capped:
    for error in 0.5, 1:
        for D in 1024, 2048:
            runs = [(e, bits(D, ALL, error, h, objects=2 ** e)) for e in range(13)]
            e, r = ([(0, None)] + [x for x in runs if x[1]])[-1]
            print('%-7s error %.1f D = %d: %2d' % (h.__name__, error, D, e), show(r))

ROWS = (('chained', dict()), ('capped', dict(h=capped)), ('chained, witness 2^128', dict(witness=128)))


def table(**more):
    for name, row in ROWS:
        print('  %-22s' % name, *(show(bits(D, b, 0.5, **row, **more)) for D, b in COLUMNS))


print('\ndecoding slower by a constant factor, at error 0.5; the last line of a block is for 2^8 objects, D = 1024')
for slow in 2, 10, 16, 2 ** 7, 2 ** 16, 2 ** 17, 0:
    print('factor %d' % slow if slow else 'elimination in (120 nu)^2.81 steps')
    table(slow=slow)
    print('  %-22s' % 'chained, 2^8 objects', show(bits(1024, ALL, 0.5, objects=2 ** 8, slow=slow)))
nu = 6 * k * (bits(1024, ALL, 0.5)[1] * 1024) ** 2
print('the decoder at D = 1024, all leaves: 2^%.1f pairs of 36 bytes, 2^%.1f bytes' % (log2(nu), log2(36 * nu)))

# graphs_times.out, chain: 4,096 leaves, 4,095 merges and Seal, at 2.9 GHz
seconds = 4096 * 0.299 + 4095 * 0.0252 + 0.802
cycles, queries = seconds * 2.9e9, 2 ** 25
print('\nhonest work for one object: %.0f s, 2^%.1f cycles, 2^%.0f queries; bits that the attacker adds, at error 0.5'
      % (seconds, log2(cycles), log2(queries)))
for unit in 2 ** 7, 1:
    honest = (queries, cycles / unit)
    print('a step is %d cycles' % unit)
    table(honest=honest)
    print('  chained, all leaves, L = 2^4, 2^7, 2^8:',
          *(show(bits(1024, ALL, 0.5, objects=2 ** e, honest=honest)) for e in (4, 7, 8)))

print('\nwork factor K 2^84 for h (Grover):', *(show(bits(D, b, 0.5, lambda K: K * 2.0 ** 84)) for D, b in COLUMNS))
