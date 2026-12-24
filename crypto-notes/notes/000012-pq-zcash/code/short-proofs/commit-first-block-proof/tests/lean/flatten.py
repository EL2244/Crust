#!/usr/bin/env python3
# flatten.py in out : writes out the copies of a circuit file's repeated rows, in the order in which the loaders number them.
# The constraints and the witnesses stay the same. The Lean verifier reads only files without copies.
import array, sys
v = array.array('Q', open(sys.argv[1], 'rb').read())
copies, first_shifted = 1 << v[4], v[5]
sections, p = [[] for _ in range(32)], 8
for q in range(64):
    rows, entries = v[p], v[p + 1]
    ends = [0, *v[p + 2:p + 2 + rows]]
    e = p + 2 + rows
    for r in range(rows):
        row = [v[e + 4 * i:e + 4 * i + 4].tolist() for i in range(ends[r], ends[r + 1])]
        for y in range(copies if q < 32 else 1):
            sections[q % 32].append([[x + 256 * y * (x >> 8 >= first_shifted), *c] for x, *c in row])
    p = e + 4 * entries
o = array.array('Q', [*v[:4], 0, 0, *v[6:8]] + [0, 0] * 32)
for s in sections:
    o.extend([len(s), sum(map(len, s))])
    n = 0
    for r in s:
        n += len(r)
        o.append(n)
    for r in s:
        for x in r:
            o.extend(x)
open(sys.argv[2], 'wb').write(o.tobytes())
