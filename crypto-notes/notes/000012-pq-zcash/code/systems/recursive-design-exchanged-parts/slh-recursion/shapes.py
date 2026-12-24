#!/usr/bin/env python3
"""Shapes of sl and fw at the cube-root radius: 132 bits a round, least modeled time, such that fw verifies sl and rl verifies fw beside a mergeable proof."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../short-proofs/self-verifying-proof-coding'))
from search import search, pareto, rounds, Z0
ROOM = 2940   # calls that rl has left for its second child
EXTRA = 170   # calls of fw beside the model's count for its child: rounds on blocks, headers, fold
sl = pareto(search(14, 52, 0, 6, lambda _: 14336, 132, 'cube', [(4, 3), (5,), (5, 3)], range(11, 16), (18, 20, 21), range(10, 14), (16, 18), tmax=255), 0, 2)
best = []
for t, _, c, _, s in sl:
    if c <= ROOM:
        best.append((t, s, None))
    for nb in 12, 13:
        fw = [x for x in search(nb, 52, 0, 6, lambda _: c + EXTRA, 132, 'cube', [(4, 3), (5,), (3, 3)], range(12, 15), (19, 21), range(11, 14), (17, 18), tmax=255) if x[2] <= ROOM]
        best += [(t + x[0], s, x[4]) for x in sorted(fw)[:1]]
print('modeled time in steps of the 81 kB variant; sl, bits; fw, bits')
for t, s, f in sorted(best, key=lambda x: x[0])[:4] + [x for x in sorted(best, key=lambda x: x[0]) if not x[2]][:1]:
    print('%.2f' % (t / Z0), s, rounds.cert(s, 'cube'), f, f and rounds.cert(f, 'cube'))
