#!/usr/bin/env python3
"""Theorem 1(c) for the passes of the wallet of Section 6: log2 of the last term, with Gamma x cut at ten standard deviations.
The flood is sized for the cap K at the ranges that the tie proves.  Shapes come from costs/fixed.py, and caps from box/box.h."""

import os, re, sys
from math import ceil, exp, log2, pi, sqrt

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'costs'))
import fixed as F
from box_parameters import beta, row_norm, n, q, Delta

# the program's K for groups of 4 panels, and for groups of 8 with the extra half bit of an epoch tree and without it.
# An epoch tree of at most K8 panels is priced at both.
rule = r'cap = k < 4 \? \d+ : k < 8 \? (\d+) : BIG \? (\d+) : (\d+);'
K4, K8_TREE, K8 = map(int, re.search(rule, open(os.path.join(here, '..', 'box', 'box.h')).read()).groups())


def refusal(K, k, passes, extra=0):
    assert (K, k) in ((K4, 4), (K8, 8), (K8_TREE, 8)) and sum(x['panels'] for x in passes) <= K
    flood = 18.67 * beta(K, k) / sqrt(2 * pi)
    total = 0
    for x in passes:
        u = ceil(37 + extra + log2(x['per_slot'])) / 2
        rounding = 2**14 * x['per_slot'] * 4**-u + 20 * n**3 * 2**-64 + (k + 1) * n * 2**-42
        z = (Delta / 2 - 128 - q / 2**10 - 10 * 25.6 * row_norm(k, x['per_slot'])) / sqrt(
            flood**2 + q**2 * rounding / 12
        )
        total += 2 * x['panels'] * n * exp(-z * z / 2)
    return log2(total)


print('the cut itself, over 2^22 columns: %.1f' % log2(2**22 * 2 * exp(-50)))
show = lambda K, k, *a: '(%d, %d): %.1f' % (K, k, refusal(K, k, *a))
for r in 3, 10:
    w = F.wallet(*F.load(r))
    b = w['bodies'](4)
    tree = ', '.join(show(K, w['k'], [w['files']], 1) for K in ([K4] if w['k'] == 4 else [K8, K8_TREE]))
    print(
        '%d a second: window (K, k) = %s; epoch tree %s; send, ten passes over Words, %s'
        % (r, show(K4, 4, [w['tags'], b, b]), tree, show(K4, 4, [w['words']] * 10 + [w['bodies'](2)]))
    )
lg, _, L, k = F.FILES[-1]
x = F.layout(2**lg, 2**lg // 16, L, 128, 0, k, 1)
print('the largest epoch tree, %d panels, %s' % (x['panels'], show(K8_TREE, k, [x], 1)))
