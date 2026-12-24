#!/usr/bin/env python3
# Theorem E(b) without epsilon_u for set W, with the honest work of honest_work.py in place of the allowances of Section S3.
# A line gives log2 q at which the bound reaches 1/2, 2^-10 and 2^-20, and log2 of its least value, each for the hash bounds R, Y, M and M2,
# on the better of the two variants; '-' means that the bound stays above the target from about 2^30 queries on.
from math import ceil, log2 as lg
import honest_work as H
import flat_bound as B
import six_round

# flat_bound counts further work both as time and as queries to the oracles. Scans and mining ask neither oracle.
plain_run = B.run
def run(S, x, load, depth):
    more, without = plain_run(S, x, load, depth), plain_run(S, x, load[:4], depth)
    return more[:4] + without[4:7] + more[7:]
B.run = run

W = B.SETS['W134']
up = lambda v: ceil(10 * lg(v)) / 10
best = lambda values: max((v for v in values if v != '-'), default='-')
def levels(load, target): return ' '.join(str(best(B.level(W, load, r, v, 'KL', target) for v in ('key', 'read'))) for r in 'RYMD')
def full(job):
    label, load = job
    floor = ' '.join(str(B.r1(min(B.total(W, x, load, r, v, 'KL') for x in (20, 30, 38, 46) for v in ('key', 'read')))) for r in 'RYMD')
    return '%s %s: %s | floor %s' % (label, load, ' | '.join(levels(load, t) for t in (.5, 2**-10, 2**-20)), floor)
def half(job): label, load = job; return '%s, 2^%.1f steps: %s' % (label, load[4], levels(load, .5))
def room(job):
    "The most further work, in half bits, that leaves the bound at most 1/2 beside 2^x queries."
    label, load, x = job; out = []
    for r in 'RYMD':
        y = 64
        while min(B.total(W, x, (*load, y + .5), r, v, 'KL') for v in ('key', 'read')) <= .5: y += .5
        out.append(y)
    return '%s, beside 2^%d queries: %s; forty years of mining at 10^%.1f solutions a second' % (label, x, ' '.join(map(str, out)), lg(2**min(out) / H.FORTY_YEARS / H.solution('words')) / lg(10))
def middle(job):
    "The middle set with pins, as in the table of Section S3, at a given number of oracle queries a transaction; hash bounds R and Y."
    engine, hits, queries = job; plain = six_round.run
    def counted(S, x, L, *a): r = list(plain(S, x, L, *a)); r[6] = r[7] = r[2] + r[0] * 2**queries; return r
    six_round.run = counted; L = six_round.LOADS['caps']
    out = [[six_round.level('middle', L, r, engine, t, hit=hits) for r in 'RY'] for t in (.5, 2**-10)]
    out.append([B.r1(min(six_round.total('middle', x, L, r, engine, hit=hits) for x in (20, 28, 34, 40, 46, 52))) for r in 'RY'])
    six_round.run = plain
    return 'middle, pins, engine %s, 2^%.1f queries a transaction: %s' % (engine, queries, out)

if __name__ == '__main__':
    load = lambda m, least=8, types=1: (38, 8, up(H.mean(lambda K: H.transaction('W', K, m, least, types))), up(H.N * H.mean(lambda K: H.reading('W', K, m, 1, types))))
    def forty(m):
        w = H.wallet('W', 512, m)
        return (34, 8, up(sum(w.values()) + H.block_prover('W', 1024, 512, m) / 910), up(2**34 * (H.reader('W', 1024, 512, m)[0] / 910 + w['check'] + 32)))
    gates = load('gates'); seconds = H.BLOCKS * 75
    print("A load is (log2 N, units a step, log2 steps a transaction, log2 of T' - T).", flush=True)
    B.show([(full, j) for j in (('allowances', B.LOADS['caps']), ('words', load('words')), ('time', load('time')), ('gates', gates), ("gates, with the allowance for T' - T", (*gates[:3], 70)),
                                ('gates, one to a proof', load('gates', 1)), ('gates, lists of up to 8 types', load('gates', 8, 8)),
                                ('forty years, allowances', B.LOADS['time']), ('forty years, gates', forty('gates')))])
    print('With further work, log2 q at 1/2. The fullest chain takes the allowances or the count in gates; forty years take the count in gates.', flush=True)
    scans = [(w, j) for w in (20, 30) for j in (1, 64)]
    B.show([(half, ('fullest chain, %s, 2^%d wallets, %d addresses each' % (n, w, j), (*L, up(2**w * H.N * H.scan(j))))) for n, L in (('allowances', B.LOADS['caps']), ('gates', gates)) for w, j in scans]
         + [(half, ('forty years, 2^%d wallets, %d addresses each' % (w, j), (*forty('gates'), up(2**w * 2**34 * H.scan(j))))) for w, j in scans]
         + [(half, ('forty years, mining at 10^%d solutions a second' % r, (*forty('gates'), up(H.FORTY_YEARS * 10**r * H.solution('words'))))) for r in (6, 8, 10)]
         + [(half, ('fullest chain, mining at 10^%d solutions a second' % r, (*gates, up(seconds * 10**r * H.solution('words'))))) for r in (6, 8, 10)])
    print('Room for further work, log2 steps.', flush=True)
    B.show([(room, (n, L, x)) for n, L in (('fullest chain, gates', gates), ('forty years, gates', forty('gates'))) for x in (60, 40)])
    q = up(H.queries('middle'))
    print('The middle set at the allowance of queries for the base set and at its own count, with folds that draw 128-bit challenges. log2 q at 1/2 and 2^-10, and the least value.', flush=True)
    B.show([(middle, (e, h, v)) for e, h in (('n', False), ('f', True), ('nc', False)) for v in (22.5, q)])
