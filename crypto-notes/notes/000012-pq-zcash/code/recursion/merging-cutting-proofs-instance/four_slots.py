# Round errors, log bytes and bits with the four-slot, eight-round node type; decoding margins of the leaves.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import *

cb, G, Wd, l, t, r, m = 4, 28, 2, 65536, 29, 690, 200
k2_ = 2 * k
Th = k2_ + 3 * r - 1
m2 = 4 * G + 3 * Wd
st = [(i + 1) * l // t - i * l // t for i in range(t)]
# -log2 of the eight errors of Theorem S5. Round 1 has rows of length 2k and seeds in GF(2^32), so 2/2^32 per
# coefficient.
e = [
    31 * (r + 1) - lC(l, k2_ + 2 * r + 1) + lC(Th - r, k2_ + r),
    128 - lg(3),
    128 - lg(5 * 63),
    128 - lg(5 * (m2 - 1)),
    128 - lg(2 * m - 2),
    128 - lg(4 * (cb - 1)),
    128 - lg(k + 16 * r - 1),
    t * lg(t / Th) + sum(map(lg, st)),
]
print(
    'four slots, error bits',
    ['%.2f' % x for x in e],
    'log bytes',
    8 * 62 + 16 * 4 + 3 + sum((b + 13) // 8 for b in [10, 18, 10, 10, 10, 10, 10, 17]),
)
E = [dict(nm='any four', cb=4, r=8, l=l, t=t, k2=364, e=e, b=[10, 18, 10, 10, 10, 10, 10, 17])]
A = six()
B = A + E
# One more choice of the extractor's free parameters (l_j/k_j and the shares of alpha) for best() to try. Any choice
# gives a valid bound.
SH.append(((16, 8, 2), (0.1, 0.15, 0.75)))
for sig in (56, 62):
    print('seal, truncated', sig, best(B, sig, use=sig, seal=1), flush=True)
# leaves: 2e <= v - k - 2r
for nm, kk, r_, v, e_ in (
    ('spend', 512, 98, 866, 79),
    ('approval', 160, 19, 307, 54),
    ('two nodes', 1621, 135, 2026, 67),
):
    print(nm, 2 * e_ <= v - kk - 2 * r_, (v - kk - 2 * r_) // 2)
