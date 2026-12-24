#!/usr/bin/env python3
# test.py: reads records back from a table of three blocks, shows what two queries under one seed give away, and forces a refusal to reply.
import random, subprocess, tempfile
from private_read import *
R, NB, rnd = 2048, 3, random.Random(1)
recs = rnd.randbytes(R * NB * RW)
g = Get(R)
g.put(0, recs, [H(bytes([i])) for i in range(NB)])
_, salts, shared = g.offer
up, down = L.gt_up(R, NB), L.gt_down()


def query(place, seed):
    x = B(up)
    L.gt_query(PAR, R, NB, 0, place, seed, x)
    return x.raw


places = [0, R - 1, R, R * NB - 1] + [rnd.randrange(R * NB) for _ in range(28)]
seeds = [rnd.randbytes(32) for _ in places]
replies = g.answer(b''.join(map(query, places, seeds)))


def decode(i, seed):
    o = B(RW)
    L.gt_decode(PAR, R, 0, places[i], salts[places[i] // R], seed, shared, replies[i * down:(i + 1) * down], o)
    return o.raw == recs[places[i] * RW:(places[i] + 1) * RW]


print('bytes of a query', up, '| of a reply', down, '| shared by all reads of the table', len(shared))
print('records read back', sum(decode(i, s) for i, s in enumerate(seeds)), 'of', len(places), '| under a wrong seed', sum(decode(i, seeds[i - 1]) for i in range(len(places))))
# a query starts with 3 bytes for each position in a block, then 3 bytes for each block
differ = lambda a, b: sorted({i // 3 for i in range(3 * (R + NB)) if a[i] != b[i]})
print('one seed, position 5 of block 0 and position 700 of block 2: entries that differ', differ(query(5, seeds[0]), query(2 * R + 700, seeds[0])))
print('two seeds: entries that differ', len(differ(query(5, seeds[0]), query(2 * R + 700, seeds[1]))), 'of', R + NB)
# with a norm limit that no block meets, all four candidates for the online block fail
with tempfile.TemporaryDirectory() as tmp:
    here = os.path.dirname(os.path.abspath(__file__))
    subprocess.run('clang -O3 -march=native -ffp-contract=off -w -fPIC -shared -DLU=1 read.c -o %s/l.so -lm -lpthread' % tmp, shell=True, check=True, cwd=here)
    S = C.CDLL(tmp + '/l.so')
    S.gt_new.restype = V
    t, o = V(S.gt_new(PAR, I(R), 0)), B(down)
    S.gt_put(t, 0, NB, recs, I(R * NB), b''.join(salts))
    S.gt_answer(t, query(5, seeds[0]), 1, o, (C.c_int * NB)(*range(NB)), NB)
    print('last bytes of the honest replies', sorted({replies[(i + 1) * down - 1] for i in range(len(places))}), '| under an impossible norm limit', o.raw[-1], 'after', len(o.raw[:-1].strip(bytes(1))), 'nonzero bytes')
