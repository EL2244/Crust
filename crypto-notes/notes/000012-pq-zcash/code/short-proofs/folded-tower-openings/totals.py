#!/usr/bin/env python3
"""Totals over the levels: the extractor's inputs (after Theorem 1), and the errors and the price of grinding (Section 6).

Usage: totals.py [levels.tsv]

It chooses a, j and D as level_bits.py does. Only the rounds at the samples, folds and points are counted.
"""

import sys
from fractions import Fraction
from math import log2

from level_bits import Q128, ROOTS, bits, down, points_error, way_unique, way_values


def column_bytes(name, level, R):
    """Level 0 has 128 rows of 4 bytes, and in the block proof one more row of 16. Later levels have 2^R rows of 16."""
    if level:
        return 16 << R
    return 128 * 4 + (16 if name.startswith('top') else 0)


def main():
    proofs, points, oracles = {}, [], []
    for line in open(sys.argv[1] if len(sys.argv) > 1 else 'levels.tsv'):
        if line[0] == '#':
            continue
        kind, *fields = [int(v) if v.isdigit() else v for v in line.split()]
        if kind == 'level':
            name, level, R, l, n, k, t, g_points, g_folds, samples, coded = fields
            budget = 1 << (g_folds - 4)
            if samples:
                x = way_values(Q128, R, l, n, k, samples - 3 * coded, budget, ROOTS, False)
                A, j, rounds = x.A, x.j, [(x.eta, g_folds)] + R * [(x.fold_error, g_folds)]
            else:
                A, _, j, bad = way_unique(R, n, k, budget, ROOTS, 0)
                rounds = R * [(Fraction(bad + ROOTS, Q128), g_folds)]
            rounds.append((points_error(n, A, t, Fraction(1, Q128)), g_points))
            assert A >= k + 2 * R * j
            proofs.setdefault(name, []).extend((error, g, level) for error, g in rounds)
            points.append((k + 2 * R * j, name, level))
            oracles.append((n * column_bytes(name, level, R), name, level))
        elif kind == 'history':  # j = 0, and later levels have 2^R rows of 24 bytes
            level, k, t, log_stratum, _, _, R = fields[:7]
            points.append((k, 'history', level))
            oracles.append(((t << log_stratum) * (24 << R if level else 128 * 4), 'history', level))

    print('most points that the extractor decodes from, k + 2Rj: %d (%s %d)' % max(points))
    print('largest oracle before salts: %d bytes (%s %d)' % max(oracles))
    print('proof, weakest round without grinding (level), sum of errors without grinding, expected hashes of grinding')
    for name, rounds in proofs.items():
        worst, _, level = max(rounds)
        hashes = sum(2**g for _, g, _ in rounds)
        total = sum(error for error, _, _ in rounds)
        print(name, down(bits(worst), 2), '(%d)' % level, down(bits(total), 2), hashes, '2^%.1f' % log2(hashes))


if __name__ == '__main__':
    main()
