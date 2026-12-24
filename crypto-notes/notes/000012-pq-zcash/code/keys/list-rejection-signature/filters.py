#!/usr/bin/env python3
"""Key filters. 'make' derives constants from sampled keys; without arguments the pass rates of filters.txt are measured.

Rule: p_hi and x_9 are the 0.68 quantiles of the mean and of the largest deviation, p_lo the 0.14 quantile of the least
value, x_0 = p_lo - p_hi, the knots are equally spaced, and Y_i is the 0.945 quantile among keys that pass the rest.
The constants of set 3 are chosen, and these levels are fitted to them: the rule comes within 4 units in x and 5% in Y.
Any filter is valid; it only sets the pass rate and the overflow bound."""
import sys
from math import sqrt
from sets import *


def make(i, n=20000):
    U = weight(i) << 6
    g0, lo, hi = (a / U for a in enclosure(i, keys(i, n, np.random.default_rng(i))))
    phi, x9 = int(np.ceil(np.quantile(g0, 0.68))), int(np.ceil(np.quantile(hi.max(1), 0.68)))
    plo = int(np.quantile((g0 + lo).min(1), 0.14))
    x = [int(round(plo - phi + j * (x9 - plo + phi) / 9)) for j in range(10)]
    h = hi[(g0[:, 0] <= phi) & ((g0 + lo).min(1) >= plo) & (hi.max(1) <= x9)]
    Y = [int(np.ceil(np.quantile(2 * np.maximum(h - x[j], 0).sum(1), 0.945))) for j in range(1, 9)]
    return [phi, plo] + x + Y


if __name__ == '__main__':
    if sys.argv[1:] == ['make']:
        for i in SETS:
            print(i, *make(i))
    else:
        n = 20000
        print('set, pass rate, standard error on', n, 'fresh keys')
        for i, f in filters().items():
            p = passes(i, f, enclosure(i, keys(i, n, np.random.default_rng(100 + i)))).mean()
            print(i, '%.3f %.3f' % (p, sqrt(p * (1 - p) / n)))
