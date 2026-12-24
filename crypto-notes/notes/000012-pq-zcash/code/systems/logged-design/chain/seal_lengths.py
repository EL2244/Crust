"""seal_lengths.py M|Q : lengths of block proofs over all shapes, in the form of shared/logged-design/seal_lengths.txt:
kind, stage, parity of the anchor, payments, tops, bytes, 1 if the proof verified. Lists past the number of releases repeat items."""
import os, sys
stage = sys.argv.pop(1); os.environ.update(REAL='lans', BR='0:%s:256' % stage)
from blocks import *
shapes = [int(l.split(',')[0]) for l in open(HERE + '/../../../shared/logged-design/seal_shapes.txt')]
most = ev('MOST', 1170 if stage == 'M' else 1129); n = min(most, 910); N = fund(2 * 910 + 32); A = [d.addr(0, 5) for d in D_]
pay = lambda i: H[i % 8].pay(W.F, [(A[(i + 1) % 8], 1000 + i, b'x')], fr(i), first=i & 8, ins=N[i % 8][i // 8 * 2:i // 8 * 2 + 2])[0].wire()
R = list(map(rrel, pmap(lambda i: cached(i, lambda: pay(i)), range(n)))); o = join(R); C_ = list(o.ct(W.F).values())

def measure(kind, payments, tops, I):
    b = P.close(I, b'\0'); print('LEN', kind, stage, 0, payments, tops, len(b), int(P.verify(I, b'\0', b)), flush=True)
def largest(J, top, make):      # the most items, up to top, whose list fits J sites
    lo, hi = 0, top
    while lo < hi:
        m = (lo + hi + 1) // 2
        if 0 <= P.sites(make(m)) <= J: lo = m
        else: hi = m - 1
    return lo
def sweep(kind, tops, top, make, extra):
    for k in sorted({largest(J, top, make) for J in shapes} - {0}): measure(kind, k, tops, make(k))
    for k in extra:      # the sizes that the pages quote, on several lists
        for shift in range(6 if k < 100 else 2): measure(kind, k, tops, make(k, 97 * shift + 1))

sweep('pair', 0, most, lambda k, o=0: [(0, C_[(i + o) % n]) for i in range(k)], [k for k in (1, 2, 3, 5, 16, 75, 300, 910) if k <= most])
if stage == 'M':
    [c.ok() for c in C_]; four = merge(W.F, join(R[:16])); one = merge(W.F, four, ty=3)
    for kind, x, counts in (('one', one, (1,)), ('four', four, (1, 2, 8))):
        t = x.tops[0]; top = (2, derive(P, t, x.ct(W.F), set())[0], t.body)
        for m in counts: sweep(kind, m, min(8192 - m, 8 * most), lambda k, o=0: [top] * m + [(1, C_[(i + o) % n]) for i in range(k)], (1, 2, 5, 16, 75, 300, 910) * (m == 1))
