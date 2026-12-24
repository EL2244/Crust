#!/usr/bin/env python3
# The link's rounds with their errors, and the shortest shapes of its opening test.
# shapes.py K : for a code of dimension K, lists, for each number of grinding bits at the points, the shortest shape whose seeds and points err at most 2^-132.
# shapes.py K SHAPE : counts the rounds of this shape and sums their errors.
import math, sys
from fractions import Fraction as Fr
lg = lambda n: (n - 1).bit_length()
lb = lambda n, k: (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)
K, CELLS, PADS = int(sys.argv[1]), 21, 438
W = 8 * CELLS + 20

def lane_steps():
    for level, bits in enumerate((5, 7, 9, 11)):
        yield from [(False, 4 if level else 5)] * 8 + [(False, 5 if level < 2 else 4)] * bits + [(True, 7 if level else 10)]

def rounds(r):
    "(name, degree, grinding bits); a shared step has the larger of its two degrees, which is always the lane's"
    s = [('first challenges', 8, 8), ('first challenges', 8, 8), ('eta, mu', 4, 6)]
    s += [('lane values' if v else 'lane round', d, lg(d) + 4) for v, d in lane_steps()]
    s += [('eq, two bits', 4, 6)] * 4 + [('radix (4,3)', 9, 8)] * 6 + [('one factor', 1, 6), ('radix (3,2)', 4, 6)]
    f = [('radix (3,2)', 4, 6)] + [('radix (4,2)', 6, 7)] * 3
    z = K // 16 + r - 1
    return s + f + [('ring switch', 2, 5)] + f + [('b', 3, 6)] + [('radix (4,2)', 6, 7)] * 2 + [('zeta', z, lg(z + 1) + 4)] + [('radix (4,2)', 6, 7)] * 5

def seeds(n0, r, n1): return (r + 1) * (64 - math.log2(W)) - lb(n0, K + 2 * r + 1) + lb(n1 - r - 1, K + r)
def points(n0, t, r, n1, g): return g - math.log2(((max(n1, K + 127 + r) - 1) / n0) ** t + t * 2.0 ** -128)
def size(t, dd, cf, r):
    column = 2 * (CELLS + 3) + 10
    return 8 * (column + 1) // 4 // 8 * 32 + 32 + 8 * (K + r) + 16 * (PADS - 4 + 65 + K // 16) + 2 * (K + 127) + 4 * (len(rounds(r)) + 1) + t * (8 * column + 48 * dd + 32 * cf)

if len(sys.argv) > 2:
    _, t, dd, cf, rho, n1, g = map(int, sys.argv[2].split(',')[:7])
    r, n0 = rho - 1, t << dd + cf
    s = rounds(r)
    assert all(d <= 2 ** (b - 4) for _, d, b in s) and n1 >= K + 3 * r
    es, ep = seeds(n0, r, n1), points(n0, t, r, n1, g)
    total = float(sum(Fr(d, 2 ** b) for _, d, b in s)) * 2.0 ** -128 + 2 ** -es + 2 ** -ep
    print('rounds', len(s) + 2, 'seeds 2^-%.2f points 2^-%.2f' % (es, ep), 'largest 2^-%.2f' % min(es, ep, 132), 'sum 2^-%.2f' % -math.log2(total))
    print('mean tries of grinding 2^%.1f' % math.log2(sum(2 ** b for _, _, b in s) + 2 ** g), 'bytes', size(t, dd, cf, r))
else:
    for g in range(12, 21):
        best = None
        for dd, cf in (10, 0), (10, 1), (12, 0):
            for t in range(8, 33):
                n0 = t << dd + cf
                if n0 > 65536: break
                for r in range(60, 140):
                    n1 = K + 3 * r
                    while n1 < 2000 and seeds(n0, r, n1) < 132: n1 += 1
                    if points(n0, t, r, n1, g) >= 132:
                        best = min(best or (10 ** 9,), (size(t, dd, cf, r), t, dd, cf, r + 1, n1))
                        break
        print('grinding', g, 'bytes %d shape 0,%d,%d,%d,%d,%d,%d' % (*best, g), 'points', best[1] << best[2] + best[3])
