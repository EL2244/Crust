#!/usr/bin/env python3
"""short_samples.py: the layers with short samples (groups 3, 4). Target 132 bits a round, grinding included; least sample counts without and with the stepwise bound."""
import json
from multiprocessing import Pool
from bounds import *
def cls(m):
    b = m.bit_length(); h = 1 << b - 1; return [128 - (b - (j + 1 < h and j + 1 + h > m)) for j in range(m)]
def run(x):
    g1, g2 = x['g1'], x['g2']; sh = Sh(x['n'], x['k'], 32, x['s'], x['A']); o = prep(sh, 132 - g2, x['r0'], 4)
    mk = (lambda l: Law('iid', 32, 4, l, x['lA'][0], x['wp'], True)) if x['kind'] == 'iid' else (lambda l: Law('strata', 32, 4, l, cls(l), x['wp'], True))
    b1, b2 = eps1(sh, mk(x['l']), o, False), eps1(sh, mk(x['l']), o, True)
    x.update(rho=b2[1], gen=g1 - b1[0], stp=g1 - b2[0], pair=g1 - b2[2], split=g1 - b2[3], l1=least(sh, mk, o, 132 - g1, False, 8, 600), l2=least(sh, mk, o, 132 - g1, True, 8, 600))
    last = sh.e - x['s'] * 32 * min(x['r0'] + 1, 4); x['gmax'] = g2 - last; return x
R = [x for x in json.load(open('layers.json')) if x['grp'] in (3, 4)]
for x in R:
    x['g1'], x['g2'], x['gq'] = (x[t][1] + 132 for t in ('t1', 'tg', 'tq')); q = x['q']
    x['bq'] = x['gq'] - q * log2((x['A'] - 1) / (1 if x['qk'] == 'iid' else q)) + sum(map(log2, x['st'])); x['bz'] = x['lz'] + x['gz'] - log2(x['H'] - 1 + x['r0'])
with Pool() as P: R = P.map(run, R, 1)
for x in R: print('n 2^%.1f k %d A/k %.2f s %d %s wp %d rho %d l %d | eps1 bits general %.1f stepwise %.1f (pairs %.1f split %.1f) last term of gamma %.1f fold %.2f queries %.2f | least l %d / %d %s' % (log2(x['n']), x['k'], x['A'] / x['k'], x['s'], x['kind'], x['wp'], x['rho'], x['l'], x['gen'], x['stp'], x['pair'], x['split'], x['gmax'], x['bz'], x['bq'], x['l1'], x['l2'], 'OK' if x['stp'] >= 132 and x['bq'] >= 132 else 'MISS'))
rg = lambda v: '%.2f-%.2f' % (min(v), max(v))
print('fold bits', rg([x['bz'] for x in R]), '; grinding at fold, sample, gamma, points', *((min(x[t] for x in R), max(x[t] for x in R)) for t in ('gz', 'g1', 'g2', 'gq')))
print('false claim over target: s=1', rg([128 + x['g2'] - 132 for x in R if x['s'] == 1]), 'last term, all', rg([x['gmax'] - 132 for x in R]))
print('shapes', len({(x['n'], x['k'], x['l'], x['A'], x['s'], x['kind'], x['q'], x['wp']) for x in R}), '; group 4 without the stepwise bound', rg([x['l1'] / x['l'] for x in R if x['grp'] == 4]), '; split binds, s=1', sum(x['split'] < x['pair'] for x in R if x['s'] == 1), 'of', sum(x['s'] == 1 for x in R))
