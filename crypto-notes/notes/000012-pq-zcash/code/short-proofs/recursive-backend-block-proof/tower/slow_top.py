#!/usr/bin/env python3
# slow_top.py core-seconds > levels.tsv
# Levels for the top's smallest format that give the shortest proof within a modelled amount of work. The numbers of
# opened columns come from ../../folded-tower-openings/level_bits.py, which also checks the output. The unit costs
# are measured ones, and only steer the search.
import itertools
import os
import sys
from fractions import Fraction
from math import log2

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../folded-tower-openings')
from level_bits import way_values

FIELD, REST, TRY = 2 ** 128, 0.17, 27e-9  # seconds outside the commitment; seconds for one try of a nonce
# folds, variables, message length, samples sent, coded, bytes of a column, seconds for a column
LEVELS = [(8, 25, 23040, 14, 1, 608, 0.47e-6), (4, 17, 1440, 7, 0, 256, 0.17e-6), (3, 13, 180, 6, 0, 128, 0.08e-6)]


def options(folds, variables, k, samples, coded, column, cost):
    for lg_n, fold_bits in itertools.product(range(16, 25), (15, 17, 19)):
        n = 1 << lg_n
        if n < 32 * k:
            continue
        agreement = way_values(FIELD, folds, variables, n, k, samples - 3 * coded, 1 << fold_bits - 4, 2 + 2 * coded, 1)
        if not agreement:
            continue
        for bits in range(16, 28):
            t = 1
            while Fraction(agreement[0] - 1, n) ** t + Fraction(1, FIELD) > Fraction(2 ** bits, 2 ** 132):
                t += 1
            yield (t * (column + 32 * (lg_n - log2(t))), n * cost + TRY * (2 ** bits + (folds + 1) * 2 ** fold_bits),
                   (folds, variables, n, k, t, bits, fold_bits, samples, coded))


def front(points):
    best, out = 1e99, []
    for p in sorted(points, key=lambda p: p[1]):
        if p[0] < best:
            best = p[0]
            out.append(p)
    return out


fronts = [front(options(*level)) for level in LEVELS]
choice = min((c for c in itertools.product(*fronts) if REST + sum(p[1] for p in c) <= float(sys.argv[1])),
             key=lambda c: sum(p[0] for p in c))
for i, p in enumerate(choice):
    print('\t'.join(map(str, ('level', 'top0', i) + p[2])))
