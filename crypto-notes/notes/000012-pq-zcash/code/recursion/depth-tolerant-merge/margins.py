#!/usr/bin/env python3
"""The probabilities of Lemma 8(c) and (d), and the margins of the tests that Section F argues heuristically."""
import os
import sys
from math import exp, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'module-sis-forgetting-merge'))
from completeness import BETA, CELLS, D, S0, S1, cell_fails, digits, plane_fails, psi_fails

FILL = 150e6  # hypothesis of Lemma 8(d) on the ungated digit columns of one slot
# Per slot: failure of the ranges on v, squared norm of all but the bit columns, columns with cells up to
# about 128 (cap on a cell, cap on the squared norm), and squared caps on the cells of the other digit columns.
SLOTS = {
    'node': (psi_fails(BETA, 2 ** 29) + 5 * psi_fails(sqrt(S0), 2 ** 25), 300e6 + S1 + FILL,
             [(125, S1), (128, S0)], 8 * 32 ** 2),
    'leaf': (8 * psi_fails(sqrt(S0), 2 ** 25), (2 * 14.6 + 3.5 + 3.04 + 4 * 1.74) * 1e6 + 4 * S0 + FILL,
             [(128, 4 * 1.74e6), (128, 6.54e6)], 2 * 16 ** 2 + 6 * 32 ** 2),
}
BIT_COLUMNS = 8

for shape in (('node', 'node'), ('node', 'leaf'), ('leaf', 'leaf')):
    a, b = (SLOTS[s] for s in shape)
    omega = a[1] + b[1] + BIT_COLUMNS * CELLS
    plane, cell = plane_fails(omega), cell_fails(a[2] + b[2], a[3] + b[3] + BIT_COLUMNS)
    print('%s + %s: round 1 passes with probability at least %.3f; omega at most %.0f million, Z_1 fails at most '
          '%.3f, cells %.3f, round 3 passes at least %.3f' % (*shape, 1 - a[0] - b[0], omega / 1e6, plane, cell,
                                                             1 - plane - cell))

print('heuristic margins, for uniform digits and words')
lane = digits(CELLS // 16)[0]  # one field lane; the counts of lanes are those of layout.md
print('  T and two wire columns: %.0f million, against %.0f' % ((10 + 15 + 9) * lane / 1e6, FILL / 1e6))
print('  a full page: %.0f million, against %.0f; the bound on Z_1 is %.2f million' % (16 * lane / 1e6, S0 / 1e6, S1 / 1e6))
copies = 8 * 1284 * (2 * 38 ** 2 + 13) + D * 128 ** 2  # M_c at its largest: eight true copies of the x_I, a nonce
print('  Z_0 and five pages: at most %.0f million, against 300' % (((3 * 16 + 10 + 15) * lane + copies) / 1e6))
second, fourth = (sum(x ** e for x in range(-16, 16)) / 32 for e in (2, 4))
for name, rows, cap in (('Z_0 or Z_1', 317, 14.6e6 / 4), ('low rows of Z_x', 74, 3.5e6 / 4)):
    mean, dev = rows * D * second, sqrt(rows * D * (fourth - second ** 2))
    print("  a leaf's part of %s: %.2f million, cap %.3f, %.0f standard deviations apart"
          % (name, mean / 1e6, cap / 1e6, (cap - mean) / dev))
for name, pages, rounds in (('node', 5, 3), ('leaf', 2, 2)):
    fail = (pages * 384 + rounds * 32) * 2.0 ** -16 + rounds * 64 * 2 * 2.0 ** -12
    print('  word test: a %s retries some round with probability %.3f' % (name, fail))

# The prototype's table for psi: 127 thresholds, each rounded by at most 2^-128, and nothing beyond size 63.
weight = [exp(-pi * x * x / 12.7 ** 2) for x in range(200)]
tail = 2 * sum(weight[64:]) / (2 * sum(weight) - 1)
print('psi from the table: statistical distance at most 2^%.1f' % log2(97 * D * (tail + 127 * 2.0 ** -128)))
