#!/usr/bin/env python3
"""Where the quantum bound stops (S9), and the KEM's terms (S10). All figures are lg unless marked.

The bound and its estimates are those of quantum_digits.py.
Usage: python3 quantum_sizes.py"""

from math import ceil, log10, log2 as lg, sqrt

import quantum_digits as qd

P, R = qd.P, qd.READINGS
row = lambda name, f: print(name + ':', *('%.1f' % f(rd) for rd in R))
print('readings', *R)

# The finders of Lev, at 2^44 approvals and small q.
N, Q, T, Tp, qc, qb, tK = qd.run(30, 62)
a = ceil(sqrt(N))
print('Lev, first form: time %.1f, weight %.1f' % (lg(2 * tK), lg(N * N / 2)))
print('Lev, second form: time %.1f, weight %.1f' % (lg((2.5 * a + 1) * tK), lg(4 * a)))
print('success that keeps the first form below 2^-31: %.1f' % (-31 - lg(N * N / 2)))
row('ideal value of that success', lambda rd: lg(qd.col(2 * tK, 512, rd)))

# The time of the programs that fill columns, at the free numbers that the search ends with.
col, eng, seen = qd.col, qd.eng, []


def col_seen(c, s, rd):
    seen.append(c)
    return col(c, s, rd)


def eng_seen(*args):
    seen.clear()
    return eng(*args)


def sizes(x, rd, types, routes):
    qd.col, qd.eng = col_seen, eng_seen
    best = min((qd.opt(S, x, 62, rd, rt, 0)[0], max(seen)) for S in types for rt in routes)
    qd.col, qd.eng = col, eng
    return lg(best[1])


groups = lambda x, rd: sizes(x, rd, [qd.OCTET], ('key', 'read'))
approvals = lambda x, rd: sizes(x, rd, [dict(qd.APPROVAL, l=l) for l in (4096, 16384)], ('ap',))
for x in (30, 45, 55, 60.7, 63.7):
    row('program for groups at lg q = %s' % x, lambda rd: groups(x, rd))
for x in (30, 45, 55, 60.7):
    row('program for approvals at lg q = %s' % x, lambda rd: approvals(x, rd))


# The classical work from which the supply bound is above 1/2 at small q.
def limit(rd):
    lo, hi = 74, 86
    for _ in range(10):
        y = (lo + hi) / 2
        lo, hi = (lo, y) if qd.total(30, rd, y=y) > 0.5 else (y, hi)
    return hi


row('limit, every step counted as a query', limit)
print("the term 2^19 Q^3 p_0 reaches 1/2 at: %.1f" % ((256 - 19 - 1) / 3))
run = qd.run


def run_quiet(x, y):
    """As run, but the 2^y steps ask neither oracle."""
    N, Q, T, Tp, qc, qb, tK = run(x, y)
    quiet = run(x, 62)
    return N, Q, T, Tp, quiet[4], quiet[5], tK


qd.run = run_quiet
quiet = {rd: limit(rd) for rd in R}
row('limit, steps that ask neither oracle', quiet.get)
row('Col_255 at that limit', lambda rd: lg(col(run(30, quiet[rd])[3], 255, rd)))
qd.run = run
years = lg(40 * 365.25 * 86400)
for y in (78.7, min(quiet.values())):
    print(
        'Equihash solutions a second, 2^18.7 steps each, for 2^%.1f in 40 years: 10^%.1f'
        % (y, log10(P(y - 18.7 - years)))
    )

# The KEM: failure rates of FIPS 203 for ML-KEM-512, -768 and -1024.
COR = (138.8, 164.8, 174.8)
for name, w, k in (('2^33 T cor', 33, 1), ('T^2 cor', 0, 2), ('2^35 q^2 cor', 35, 2), ('2^73 T cor', 73, 1)):
    print(name, 'reaches 1/2 at', *('%.1f' % ((c - 1 - w) / k) for c in COR))
print('8 U N_c at U = 2^30, N_c = 2^40: %d' % (3 + 30 + 40))
# The other terms grow as T^2 and reach 1/2 at 114.2 (bits/table.out). What is left at T = 2^114 goes to the KEM.
print('sum of advantages that keeps 114 bits: %.1f' % (lg((1 - 2 ** (2 * (114 - 114.2))) / 2) - 73))
