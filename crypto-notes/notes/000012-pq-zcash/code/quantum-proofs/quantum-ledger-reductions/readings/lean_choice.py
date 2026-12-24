#!/usr/bin/env python3
# The bound with pins at the free parameters that Lean proves for the base set's grinding bits, with ideal values for the hash,
# the times of Section 4 and the load of Section 8: q steps of the attacker in all, and 2^26 steps for each of 2^38 transactions.
import os, sys
from math import asinh, ceil, log, log2, pi, sqrt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from six_round import clp, col

N, ell = 2.0**38, 65536
both = lambda t: (t, t)

def times(q, tau, nu, zeta, J, steps=26):
    "T, T', the second stage of an entry game, a pass, Fill, and the second stage of a game of Fill"
    T = 8 * (q + N * 2**steps + 2**37)
    K0 = ceil(1.25 / asinh(sqrt(tau))) + 2
    T1 = (4 * K0 + 8) * T
    return T, T + 8 * 2**70, (2 * K0 + 2) * T, T1, J * 14 * pi * (nu + 2) * J * ell / zeta * T1, 70 * (nu + 3) * J * ell / zeta * T1

# base_thresholds: Fill alone, for an idle attacker, and the least weight that Find can have
*_, fill, _ = times(0, 2.0**-98, 29, .1, 36)
print('round error 1.2 * 2^-114: Fill takes 2^%.1f, and the term of Find on Y is at least 2^%.1f'
      % (log2(fill), log2(col(both(fill), 456, 'Y') / (1 - .031 - .1))))

# supply_figure: its constant and weights, at q = 2^49. Lean's Fill is not centered there, so Fill and Find get twice the time.
def figure(h, steps):
    T, Tp, entry2, T1, fill, fill2 = times(2.0**49, 2.0**-87, 8.1, .5, 28, steps)
    terms = [N * (31 * clp(both(2 * Tp), both(entry2), 416, h) + 66 * clp(both(2 * Tp), both(entry2), 512, h))]
    for m, e1 in ((227023, .23), (1, .24)):
        n = 10
        for _ in range(9): n = 1 + sqrt(8.1) * log(4 * n * 2**32) / (sqrt(.28) - sqrt(e1))
        T2 = 2 * (2 * 12 * m * ((n + 4) * T1 + 2 * Tp) + fill)
        terms += [816 * clp(both(T2), both(2 * fill2), 512, h), 5.83 * col(both(T2 + Tp), 456, h)]
    terms.append(col(both(Tp), 254, h) + col(both(Tp), 456, h))
    return terms

print('round error 1.01 * 2^-105: entry games, Fill, Find, second Fill, second Find, one run; the sum; the sum at 2^28 steps')
for h, name in (('Y', 'Y'), ('M', 'M'), ('W', 'M2'), ('R', 'R')):
    print(name, [round(log2(x), 1) for x in figure(h, 26)], '%.2f %.1f' % (.142 + sum(figure(h, 26)), .142 + sum(figure(h, 28))))
