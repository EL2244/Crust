# Expected cuts and bytes of a projected stamp over 1024 leaves, compact node counts, the cost and hiding of a
# normalization, and the extraction loss at D = 6. The cuts 19.7 and 126.8 are from tree_ladder.out.
from math import comb
from fractions import Fraction as Fr

N = 1024


def E(d):
    a = N - d
    p = lambda m: Fr(comb(N - m, a), comb(N, a)) if N - m >= a else 0
    return float(sum((N >> k) * (p(1 << k) - p(2 << k)) for k in range(10)))


B = lambda a, c: 32 * c + (2 * (a + c) - 1) / 4
for d in (10, 100, 512, 924, 1014):
    print('dropped', d, 'expected cuts %.1f' % E(d), 'bytes %.0f' % B(N - d, E(d)))
pk = max(range(1, N), key=E)
print('peak', (round(E(pk), 1), pk))
for c in (19.7, 126.8, E(512), 512):
    print('half dropped, cuts', round(c, 1), 'bytes', round(B(512, c)))
for m in (2, 8, 16):
    print('per kept, tolled at every merge, m', m, round(2 + 0.5 + 41.25 / (m - 1), 2))
cp = lambda h, c: 2 * sum(min(2**d, c) for d in range(h)) - c
print('compact nodes h=10:', [(c, cp(10, c)) for c in (1, 10, 100, 512)])
import math

print('loss bits at D=6, a=1, 2^10, 2^40:', [round(math.log2(7 * a), 1) for a in (1, 2**10, 2**40)])
print('log2 q where the union bound over 2^40 targets reaches 1: %.1f' % (128 - math.log2(7 * 2**40)))
print(
    'log2 of the calls for 2^40 targets, verifiers at 2^12 and extractors at 2^31: %.1f, %.1f'
    % (math.log2(7 * 2**52), math.log2(7 * 2**71))
)
# Quantum queries: the Q at which 7 * 10 Q^2 (2^-128 + Q / 2^256) = 1, by bisection on log2 Q.
lo, hi = 0.0, 128.0
for _ in range(60):
    mid = (lo + hi) / 2
    if 70 * 2 ** (2 * mid) * (2.0**-128 + 2 ** (mid - 256)) < 1:
        lo = mid
    else:
        hi = mid
print('log2 Q where the quantum sum reaches 1: %.1f' % lo)
print('log2 of the targets whose extraction alone takes that many calls: %.1f' % (lo - 31 - math.log2(7)))
# Normalization: the two shrinking steps of prover.out, N + a - 2 node hashes for a = 512 and 1023, and 34 calls of
# padding.
for nm, v in (('shrunk child', 1608), ('child from a wide merge', 2990), ('either child', 1608 + 2990)):
    print('normalization calls,', nm + ':', v + (N + 512 - 2) + 34, 'to', v + (N + 1023 - 2) + 34)
print(
    'log2 of sqrt(2 R (leaves + 1) 2^(256-576)) at R = 4 and 2^21 leaves: %.1f'
    % (math.log2(2 * 4 * (2**21 + 1) * 2.0 ** (256 - 576)) / 2)
)
print('1024 wallet proofs of 68 and 89 kB, in MB:', round(1024 * 68 / 1000), round(1024 * 89 / 1000))
