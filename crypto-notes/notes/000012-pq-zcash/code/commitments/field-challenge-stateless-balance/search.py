#!/usr/bin/env python3
"""Local search for a parameter set of least total bytes under the side conditions.

Usage: search.py CLASS M PLAIN [assets | binomial N]. Modulus, field and n* are those of the class;
binomial N takes a secret of variance 1 and rank N, in the formulas for a Gaussian secret.
The search starts from the set of the class. tau^2 and the squared row bounds are fixed multiples of their means
for an ideal response, and B^2 is its mean plus a multiple of the deviation. These multiples (ROOM) and the
targets in slack are fitted to the sets without hidden assets. They only steer the search: the set that it finds
is then evaluated, and its side conditions tested, by parameters.report."""
import sys
from math import log, sqrt

import numpy as np
from scipy.optimize import minimize

import parameters as P

ROOM = {128: (1.127, 2.2, 1.205), 64: (1.181, 2.31, 1.375)}


def deviation(p, t):
    return sqrt((t[2] / p['q']) ** 2 + p['d'] * p['s02'] / (12 * t[0] ** 2) + 1 / (12 * t[1] ** 2))


def build(base, x, whole=False):
    p, v = dict(base), np.exp(x)
    r = (lambda y, k=0: round(float(y), k)) if whole else (lambda y, k=0: y)
    a, b, c = p['room']
    d0 = (p['n'] + p['M']) * p['d']
    p['s02'], p['sz'] = r(v[0]) / 256, r(v[1], 1)
    p['tau2'], p['B2'] = r(a * p['d'] * p['s02']), round(d0 + b * sqrt(2 * d0))
    for i, k in enumerate(k for k in ('key', 'word', 'pad', 'plain') if p[k]):
        t = tuple(r(y) for y in v[2 + 3 * i:5 + 3 * i])
        s = deviation(p, t) * (1 if k == 'key' else sqrt(c * p['d']))
        p[k] = t + (float('%.*g' % (5 if k == 'key' else 4, s)) if whole else s,)
    return p


def search(base, d2):
    x0 = [256 * base['s02'], base['sz']] + [y for k in ('key', 'word', 'pad', 'plain') if base[k] for y in base[k][:3]]

    def slack(x):
        p = build(base, x)
        b = P.bounds(p, smooth=True)
        return [(-131.9 - b['dA']) / 100, (d2 - b['d2']) / 20, .9955 - b['bind'], log(31 / min(P.m_star(p), 1e9)) / 5,
                np.log2(p['q']) - b['slope'] - .01]
    r = minimize(lambda x: P.sizes(build(base, x), base['K'])[1] / 1000, np.log(x0), method='SLSQP',
                 bounds=[(y - 4, y + 4) for y in np.log(x0)], constraints={'type': 'ineq', 'fun': slack},
                 options=dict(maxiter=150, ftol=1e-7, eps=1e-5))
    return build(base, r.x, whole=True)


if __name__ == '__main__':
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    base = dict(P.SETS[sys.argv[1]], M=int(sys.argv[2]))
    base['room'] = ROOM[base['d']]
    if sys.argv[3] == '0':
        base['plain'] = None
    if 'assets' in sys.argv:
        base.update(assets=True, nword=3, npad=base['npad'] + 1)
    if 'binomial' in sys.argv:
        n = int(sys.argv[-1])
        base.update(n=n, sig_s=1.0, sz=base['sz'] / P.SIGMA)
    p = search(base, -132.9)
    print(' '.join(sys.argv[1:]), '|', round(256 * p['s02']), p['sz'], p['tau2'], p['B2'],
          *[(k, *map(int, p[k][:3]), float('%.5g' % (p[k][3] * 1e4))) for k in ('key', 'word', 'plain', 'pad') if p[k]])
    P.report('found', p)
