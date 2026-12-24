#!/usr/bin/env python3
# Counts that follow from the ledger's constants: the window, the epoch trees, a read, headers and capacities.
from math import log
E, L, BLOCK, WORD, HEADER = 4096, 512, 75, 32, 1500
YEAR = 365.25 * 86400 / (E * BLOCK)
print('epochs a year %.1f' % YEAR)
for name, actions in (('four actions', 4), ('change in the fee note', 3)):
    n = 100 * E * BLOCK * actions
    print('100 payments a second, %s: n = %.3g' % (name, n))
    print('  one-word rule: 2n words, %.1f GB; with L blocks of undo data, %.1f GB' % (2 * n * WORD / 1e9, (2 + L / E) * n * WORD / 1e9))
    # Just before F_f closes, at height (f+2)E - L, the sets F_f, F_(f+1) and F_(f+2) are live. They hold the second words of the versions
    # of epoch f-1, both words of those of epoch f, and both words of those of epoch f+1 mined so far.
    two = 3 + 2 * (1 - L / E)
    print('  two-word rule: %.2fn words, %.1f GB; with undo data, %.1f GB' % (two, two * n * WORD / 1e9, (two + 2 * L / E) * n * WORD / 1e9))
    print('  every published value of two epochs (two an action, one a fee note): %.1f GB' % (2 * (2 * n + n / actions) * WORD / 1e9))
    depth = 1
    while n // 3 + 1 > 4 ** depth: depth += 1
    path = 4 * WORD + 3 * WORD * (depth - 1) + 4
    print('  tree depth %d; a read makes %d hash calls, with %d bytes of leaf, siblings and position, and %d of record' % (depth, depth + 1, path, 5 * WORD + 4))
    print('  %d reads in the clear: %.0f kB' % (round(YEAR), round(YEAR) * (path + 5 * WORD + 4) / 1e3))
    print('  sorted words: %.2f GB a tree, %.2f TB a year' % (n * WORD / 1e9, YEAR * n * WORD / 1e12))
    print('  calls of 167 bytes at base 167/32: %.1f' % (log(n) / log(167 / 32)))
print('largest load at depth 14: %.0f payments a second' % ((3 * 4 ** 14 - 1) / (4 * E * BLOCK)))
print('headers: %.2f MB a day, %.0f MB a year' % (86400 / BLOCK * HEADER / 1e6, YEAR * E * HEADER / 1e6))
for rows, c in ((4096, 4), (4096, 3), (4096, 1), (8192, 4), (16384, 4)):
    print('%d rows, %d inputs: %d epochs, %.2f years' % (rows, c, (rows - 1) // c, (rows - 1) // c / YEAR))
