#!/usr/bin/env python3
"""What the time of a trial shows. Cycles of each step on the emulated device, against what the reference says happened in it."""
import collections
from multiprocessing import Pool
from device import *


def one(i):
    S, e, x = Scheme(i, 'blake3'), firmware(i, 'blake3', name='_exits'), host(i, 'blake3')
    nonce, table, rest = collections.defaultdict(set), set(), collections.defaultdict(list)
    for n in range(300):
        a, inp, _ = case(S, n, x)
        S.exits = []
        S.sign(**a)
        m = em.run(e, inp)['marks']
        steps = [(p[0], q[0], q[1] - p[1]) for p, q in zip(m, m[1:])]
        for p, q, c in steps:
            if p == 10:
                nonce[q == 20].add(c)
            if p == 20:
                table.add(c)
        for (hit, read), (p, q, c) in zip(S.exits, (s for s in steps if s[0] == 22)):
            if q == 10 and read <= S.b.part - 8 * (S.b.d == 256):
                rest[hit].append((read, c))
    (r0, c0), (r1, c1) = min(rest[False]), max(rest[False])
    line = lambda v: sorted({c - (r - S.b.k) * (c1 - c0) // (r1 - r0) for r, c in v})
    return '%d | %s %s | %s | %d | %d %s | %d %s' % (i, sorted(nonce[False]), sorted(nonce[True]), sorted(table), (c1 - c0) // (r1 - r0), len(rest[False]), line(rest[False]), len(rest[True]), line(rest[True]))


if __name__ == '__main__':
    print('set | cycles seen for nonce and weight test: failed, passed | for the table of g and the hash of w | cycles for each repeated position in the last query |')
    print('missed picks, and cycles from the end of the list to the exit, less those repeats | failed ratio tests, and the same')
    with Pool(4) as p:
        print(*p.map(one, range(1, 7), 1), sep='\n')
