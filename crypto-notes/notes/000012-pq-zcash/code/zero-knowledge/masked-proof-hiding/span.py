# The bound of Lemma 3(d), scaled down (F=2^4, K=2^16, m=3) and sampled, on random and on structured subspaces of
# codimension 5 in 16.
import numpy as np, random
from gf import *

rnd = random.Random(3)
rs = np.random.default_rng(1)
m = 3
N = 400000
KCa = np.zeros((65536, 4), int)
for x, c in KC.items():
    KCa[x] = SYM[c]


def fail(G):
    e = rs.integers(0, 65536, (m + 1, N))
    mon = [np.ones(N, int)]
    for y in e:
        mon += [mul(t, y) for t in mon]
    M = np.stack([KCa[xsum(np.stack([mul(mon[i], c) for i, c in enumerate(g) if c]), 0)] for g in G], 1)
    bad = np.zeros(N, bool)
    ar = np.arange(N)
    for c in range(4):
        p = np.argmax(M[:, :, c] != 0, 1)
        pv = M[ar, p]
        z = pv[:, c] == 0
        bad |= z
        iv = EXP[65535 - np.where(z, 0, LOG[pv[:, c]])]
        M = M ^ mul(mul(M[:, :, c], iv[:, None])[:, :, None], pv[:, None, :])
    return bad.mean()


I = np.eye(16, dtype=int)
for name, G in [('random', [[rnd.choice(FEL) for _ in range(16)] for _ in range(11)])] + [
    ('monomials without %s' % (d,), [I[i] for i in range(16) if i not in d])
    for d in [(0, 1, 2, 4, 8), (0, 2, 4, 6, 8), (0, 1, 2, 3, 4), (11, 13, 14, 15, 7), (8, 10, 12, 14, 0)]
]:
    print(name, fail(G))
print('bound', (4 * m + 1) / 16**3 / (15 / 16) ** 2)
