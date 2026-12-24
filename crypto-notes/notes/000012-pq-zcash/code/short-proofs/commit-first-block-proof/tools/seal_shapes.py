# seal_shapes.py : retunes the seal for longer proving times, and prints one shape a line for `close-input seals`.
# The search and its model of time are those of ../../proof-codecs-split-merge. It keeps the table of 1,984 blocks, so
# that the circuit file stays the same. Each shape found is then checked in exact arithmetic: the comment above it gives its
# bytes and the bits of its weakest round, by the formulas of ../../../recursion/self-verifying-proof-format/levels.py.
import os, sys
from fractions import Fraction as Fr
from math import comb, isqrt, log2
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../proof-codecs-split-merge'))
import search as S

Q = 2**192
bits = lambda x: log2(Fr(x).denominator) - log2(Fr(x).numerator)


def weakest(k, levels, seeds, A, log_mu):
    out, above = [], 1
    last = len(levels) - 1
    for l in range(last - 1, -1, -1):
        _, d, t, g = levels[l]
        n, kl = t << d, k << sum(x[0] for x in levels[l + 1:])
        error = lambda a: (Fr(a - 1, n)**t + Fr(above * (t + (l + 1 < last)), Q)) / 2**g
        lo, hi = isqrt(n * (kl - 1)) + 1, n
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lo, hi = (mid, hi) if error(mid) <= Fr(1, 2**132) else (lo, mid - 1)
        L = n * (lo - kl + 1) // (lo * lo - n * (kl - 1))
        w = 3
        while lo * lo < n * (kl - 1) * (1 + Fr(1, 2 * w))**2:
            w += 1
        fold = Fr(8, 3) * n * n * (w + Fr(1, 2))**3 / (kl - 1) + 2 * L
        front = L * 2**31 if l == 0 else comb(L, 2) * ((kl << levels[l][0]) - 1)
        out += [bits(error(lo)), bits(fold / Q), bits(Fr(max(front, 1), Q))]
        above = L
    kappa, d, t, g = levels[last]
    n, r, k2 = t << d, seeds - 1, k + (3 << log_mu) - 1
    assert A > k + 3 * r
    out += [bits(Fr(3 << kappa, 2**64)**seeds * Fr(comb(n, k + 2 * r + 1), comb(A - seeds, k + r))),
            bits((Fr(max(A, k2 + r) - 1, n)**t + Fr(t, Q)) / 2**g)]
    return min(out)


S.WORD, S.NONCE = 4.2e-6, 8e-6  # ms, fitted to the prover in shared/recursive-proof
levels = S.levels  # allow taller trees than that search does
S.levels = lambda k, kappa, first, prev, src, o, heights, *a: levels(k, kappa, first, prev, src, o, range(heights[0], 23), *a)
found = S.search(11, 208, [1984], 1, S.SH['block 60'][1], {'tcap': 7000}, (6,), [(3,), (4,), (5,), (2, 2), (2, 3), (3, 2)])
print('# the shape of the recursive design')
print('plain 11,52,0,496,6,14,36,21,4,14,14,20/113,895,4')
for budget in (500, 750, 1100, 1700, 2700, 4500, 7000):
    _, size, _, shape, _ = min((x for x in found if x[0] <= budget), key=lambda x: x[1])
    v, pin = ([int(x) for x in part.split(',')] for part in shape.split('/'))
    worst = weakest(v[6], [v[i:i + 4] for i in range(7, len(v), 4)], *pin)
    print('# ms%d: %d bytes, weakest round %.2f bits' % (budget, size, worst))
    print('ms%d 11,52,0,%s/%d,%d,%d' % (budget, ','.join(map(str, v[6:])), *pin))
