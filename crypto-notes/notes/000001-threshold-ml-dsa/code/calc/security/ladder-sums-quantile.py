"""The nine class quantiles of a log-concave law at one level are nine consecutive integers; their centre has law nu.
Prints: the count of levels at which the nine quantiles are not consecutive (0 wanted; the control fails), and the divergence at narrow widths.
Run: python3 ladder-sums-quantile.py
"""
import random
import _ladder_lift as lift
from mpmath import mp, mpf
mp.dps = 40
def quantiles(D, p):
    cl = lift.classes(D); acc = [mpf(0)] * 9; out = [None] * 9
    for x in sorted(D):
        r = x % 9; acc[r] += D[x] / cl[r]
        if out[r] is None and acc[r] > p: out[r] = x
    return out
def consecutive(D, n=2000):
    random.seed(2); bad = 0
    for _ in range(n):
        v = sorted(quantiles(D, mpf(random.random()))); bad += v[-1] - v[0] != 8
    return bad
for a, c in [(1.5, .3), (4.34, .77), (6, .5), (7.5, .1)]: print(a, c, 'levels with a gap:', consecutive(lift.gauss(mpf(a), mpf(c), int(14 * a) + 12)))
D = lift.gauss(mpf(2), mpf(-12), 60); E = lift.gauss(mpf(2), mpf(12), 60)
print('control, two bumps:', consecutive({x: (D.get(x, 0) + E.get(x, 0)) / 2 for x in range(-72, 73)}))
# narrow laws: least possible loss, KL(D mod 9 || uniform) in bits over 1,536 coefficients
from mpmath import log
for a in [1.5, 2, 2.58, 3]:
    p = lift.classes(lift.gauss(mpf(a), mpf(0), 60)); print(a, 'KL bits', round(float(1536 * sum(x * log(9 * x) for x in p) / log(2)), 1), 'loss at 192', round(float(lift.loss([(a, 1536)], 192)[0]), 1))
