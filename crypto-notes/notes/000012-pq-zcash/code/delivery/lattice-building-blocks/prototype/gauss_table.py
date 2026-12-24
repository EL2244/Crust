#!/usr/bin/env python3
"""Writes gauss_table.h: the distribution of |x| for a discrete Gaussian x of parameter 34, to 191 bits."""
from mpmath import mp, exp, floor, pi

mp.prec = 400
TAIL = 200
weight = [exp(-pi * x * x / 34 ** 2) * (2 if x else 1) for x in range(TAIL + 1)]
total, run, rows = sum(weight), 0, []
for w in weight[:-1]:
    run += w
    v = int(floor(run / total * 2 ** 191))
    rows.append('{0x%016xull, 0x%016xull, 0x%016xull},' % (v >> 128, v >> 64 & 2 ** 64 - 1, v & 2 ** 64 - 1))
with open(__file__.replace('.py', '.h'), 'w') as f:
    f.write('// Written by gauss_table.py. Row x is 2^191 Pr[|X| <= x], with |X| <= %d.\n' % TAIL)
    f.write('constexpr int GAUSS_ROWS = %d;\nconstexpr unsigned long long GAUSS[GAUSS_ROWS][3] = {\n%s\n};\n' % (TAIL, '\n'.join(rows)))
