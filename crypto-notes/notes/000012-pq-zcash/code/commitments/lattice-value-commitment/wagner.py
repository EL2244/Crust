#!/usr/bin/env python3
"""List sizes that Wagner's algorithm needs for the SIS instances of the two sets (Section G).

Merging 2^a lists of 2^s entries clears (a+1)s bits, or (a+2)s by quantum merging: the count of
../value-commitment-barriers/group_size.py. The output is a signed sum of 2^a list entries, so its squared
length is about 2^a times theirs. A list of 2^s distinct vectors in Z^m has entries of squared length w(s),
and the sum must have entries of size at most N, which limits a.

Both counts favor the attacker: with A in systematic form a row needs only log2(q / (2N+1)) bits cleared,
and the work is taken as one list. The first count lets every entry of the sum have size N. The second takes
the entries as Gaussian, and asks that one of 2^s sums have them all within N."""
import sys
from math import erf, lgamma, log, log2, sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import core_svp

Q = 67694954581
SETS = (('smaller', 2, 11072, 7, 822), ('larger', 3, 16704, 15, 947))  # rank, m, arity, block size


def weight(m, s):
    """The least w such that vectors with w entries +-1 number 2^s. Shorter vectors are far fewer."""
    def bits(w):
        return (lgamma(m + 1) - lgamma(w + 1) - lgamma(m - w + 1)) / log(2) + w
    return next(w for w in range(1, m) if bits(w) >= s)


def fits_box(m, bound, s, square):
    return square <= bound * bound * m


def fits_gaussian(m, bound, s, square):
    return -m * log2(erf((bound + 0.5) / sqrt(2 * square / m))) <= s


def least_list(rows, m, bound, fits, quantum, q=Q):
    """The least s, with its a, at which the lists clear all the rows and the sum is short enough."""
    need = rows * log2(q / (2 * bound + 1))
    for s in range(64, 2000):
        a = max(1, int(-(-need // s)) - 1 - quantum)
        if fits(m, bound, s, 2**a * weight(m, s)):
            return s, a


def main():
    for name, rank, m, arity, block in SETS:
        print(f'{name} set: {64 * rank} rows, {m} columns, bound {arity}')
        for quantum, model in enumerate(('classical', 'quantum')):
            cost = f'  {model}: lattice reduction at block size {block} costs 2^{core_svp(block, quantum):.0f}'
            print(cost + '; Wagner needs lists of')
            for fits, how in ((fits_box, 'every entry of size N'), (fits_gaussian, 'Gaussian entries')):
                s, a = least_list(64 * rank, m, arity, fits, quantum)
                print(f'    2^{s} entries at {a} levels, with {how}')


if __name__ == '__main__':
    main()
