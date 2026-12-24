# staggered_rows.py shape.. : the last layer of each four-action parameter set, as an input row for
# ../../../short-proofs/projected-quotient-staggered/certificate.cpp, which evaluates Theorem 5 of that page.
# A row holds its index, n, k, lg Q, A, e, e', c' and the bits that the sample and the two test rows need before
# grinding to reach 132 after it.
import sys
from math import log2, ceil

for i, f in enumerate(sys.argv[1:]):
    last = [l for l in open(f) if l.startswith('layer')][-1]
    p = dict(x.split('=') for x in last.split()[1:])
    depth, trees = map(int, p['dep'].split('x'))
    need = lambda key: '%.4f' % (ceil((132 - 64 + log2(int(p[key]))) * 1e4) / 1e4)
    print(
        i,
        trees << depth,
        p['k'],
        p['L'],
        p['a'],
        p['t'],
        int(p['k2']) * int(p['D']),
        p['D'],
        need('thrpin'),
        need('thrpin'),
        need('thrgam'),
    )
