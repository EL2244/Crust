#!/usr/bin/env python3
"""The history proof of the 81 kB variant when a line computes its nullifier by a whole call (Section 8).

Round errors are counted as in ../recursive-inner-proofs/levels.py, and the words sent are those of schedule.py.
"""

from fractions import Fraction as Fr
from math import comb, floor, log2
from circuits import *

q, TARGET, O, GRIND, ROOM = 2**192, 160, 14, 8, 3903
LATER = ((8192, 36, 16, 16), (512, 25, 16, 17))  # levels 1 and 2: dimension, strata, depth, grinding bits


def bits(x):
    return floor(100 * (log2(x.denominator) - log2(x.numerator))) / 100


def list_size(n, k, a):
    return n * (a - k + 1) // (a * a - n * (k - 1))


def fold_count(n, k, a):
    """The least bound on bad challenges of a fold, over the multiplicity w and the degrees d1, d2."""
    d0, best = k - 1, None
    for w in range(1, 60):
        for d1 in range(1, (w * a - 1) // d0 + 1):
            s = (2 * w * a - d0 * d1) * (d1 + 1) // 2 - n * w * (w + 1) // 2
            if s <= 0:
                continue
            t = w * a * d1 * (d1 + 1) // 2 - d0 * d1 * (d1 + 1) * (2 * d1 + 1) // 6 - n * (w**3 - w) // 6
            d2 = max(d1, w - 1, t // s)
            count = 2 * d1 * d2 + d1 * (1 + 4 * d0 * d2) * (n - d0) // (a - d0) + d1 * (1 + n - a)
            best = count if best is None else min(best, count)
    return best


def least_bits(pi, levels):
    """Bits of the weakest round, at the largest agreements for which the points keep TARGET bits, or None."""
    agree, lists = [], [1]
    for k, t, d, g in levels[::-1]:
        n = t << d
        lo, hi = k, n
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if (Fr(mid - 1, n) ** t + Fr(lists[0] * (t + 1), q)) * 2**TARGET <= 2**g:
                lo = mid
            else:
                hi = mid - 1
        if lo * lo <= n * (k - 1):
            return None  # below the Johnson radius
        agree.insert(0, lo)
        lists.insert(0, list_size(n, k, lo))
    e = [Fr(3 * lists[0] << O + pi, q), Fr(6 * lists[0], q), Fr(lists[0] << 31, q << GRIND), Fr(2, q)]
    for l, (k, t, d, g) in enumerate(levels):
        count = fold_count(t << d, k, agree[l])
        if count is None:
            return None
        e += [Fr(count + 2 * lists[l], q << GRIND)]
        e += [(Fr(agree[l] - 1, t << d) ** t + Fr(lists[l + 1] * (t + 1), q)) / 2**g]
        if l + 1 < len(levels):
            e += [Fr(comb(lists[l + 1], 2) * (k - 1), q)]
    return bits(max(e))


for words, pi, strata in ((416, 8, 56), (448, 9, 56), (448, 9, 57)):
    k = words << O - 6
    # strata, depth, grinding, column
    levels = ((strata, 16, 19, 64), (36, 16, 16, 3 * k // 8192), (25, 16, 17, 48))
    least = least_bits(pi, ((k, strata, 16, 19),) + LATER)
    sent = sum(p[0] if isinstance(p, tuple) else p for parts, _ in inner_rounds(O, pi, 1, levels) for p in parts)
    size = 8 * (sent + sum(t * (w + STATE * (d - 1)) for t, d, _, w in levels))
    calls = inner_calls(O, pi, 1, levels)[1]
    reach, pay = (ROOM - rest('hs') - calls) // LIFT, rest('pay') + calls
    print('%d words, 2^%d positions, %d strata: least bits %s' % (words, pi, strata, least or 'below %d' % TARGET))
    print('  bytes with the statement %d, calls %d, reach %d, pay %d of %d blocks' % (size, calls, reach, pay, ROOM))
