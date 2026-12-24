# The sample test on coins at K=2^16: U of dim 4; share of x with dim image < 12; for the others the number of r with
# V+rV != K.
import random, numpy as np
from gf import *

rnd = random.Random(5)
D = [0, 1, FB[1], FB[1] ^ 1]


def lag(x):
    o = []
    for d in D:
        n = e = 1
        for c in D:
            if c != d:
                n = mul1(n, x ^ c)
                e = mul1(e, d ^ c)
        o.append(mul1(n, inv1(e)))
    return o


TR = np.zeros(65536, int)
a = np.arange(65536)
t = a.copy()
for i in range(15):
    a = mul(a, a)
    t ^= a
TR = t
Y = np.arange(65536)
for name, U in (
    ('F', FB),
    ('in L', [1, LB[1], LB[2], LB[3]]),
    ('mono', None),
    ('mono', None),
    ('GF4 x', [1, int(EXP[21845]), 2, mul1(2, int(EXP[21845]))]),
):
    if U is None:
        r, s = outL(rnd), outL(rnd)
        U = [1, r, s, mul1(r, s)]
    ker = low = 0
    worst = 0
    xs = range(0, 65536, 7)
    for x in xs:
        V = [mul1(u, l) for u in U for l in lag(x)]
        k = rank2(V)
        ker += 2 ** (16 - k) - 1
        low += k < 12
        if 12 <= k < 16 and rnd.random() < 0.02:
            m = np.ones(65536, bool)
            for v in basis(V).values():
                m &= TR[mul(Y, v)] == 0
            W = Y[m]
            bad = {0} | {mul1(int(p), inv1(int(q))) for p in W if p for q in W if q}
            worst = max(worst, len(bad))
    print(
        name,
        'mean kernel-1',
        round(ker / len(xs), 3),
        '<=3; share low',
        round(low / len(xs), 5),
        '<=',
        round(3 / 31, 4),
        '; worst bad r',
        worst,
        '<=256',
    )
