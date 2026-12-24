#!/usr/bin/env python3
# merge_shape.py VARIANT BLOCKS CALLS : the three fastest unmasked shapes M with room for BLOCKS hash calls that a
# parent can verify in at most CALLS calls, with no index word in leaves. VARIANT is as in search.py. Prints model time,
# bytes, shape and calls.
import sys
from search import *

w, b, c = map(int, sys.argv[1:4])
r = set()
for lam in (30, 300, 3000):
    r |= set(
        search(
            (b - 1).bit_length(),
            200 + 4 * (w == 1),
            [b],
            w,
            1320,
            dict(tcap=700, lam=lam, tmax=200, short=1),
            (6,),
            [(4,), (5,), (4, 3), (4, 4), (5, 3), (3, 3)],
        )
    )
ix = lambda s: sum(v[2] for v in parse(s)['lv'][1:])
for x in sorted(y for y in r if y[2] - ix(y[3]) <= c)[:3]:
    print(x[0], x[1], x[3], x[2] - ix(x[3]))
