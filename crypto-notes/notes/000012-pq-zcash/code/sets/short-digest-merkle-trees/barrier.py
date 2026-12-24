# The counting barrier on small graphs.
from math import *
import itertools, random


# one leaf, exhaustive over all acyclic graphs: m inner vertices (0 is the root), n leaves
def kraft(m, n, inn):
    D = [99] * n
    for R in range(1, 2**m, 2):
        seen = 1
        st = [0]
        while st:
            v = st.pop()
            for u in range(m):
                if inn[v] >> u & 1 and R >> u & 1 and not seen >> u & 1:
                    seen |= 1 << u
                    st.append(u)
        if seen != R:
            continue
        N = 0
        for v in range(m):
            if R >> v & 1:
                N |= inn[v]
        N &= ~R
        f = bin(N).count('1')
        for i in range(n):
            if N >> (m + i) & 1:
                D[i] = min(D[i], f - 1)
    return sum(2.0**-x for x in D)


for m, n in ((3, 3), (3, 4), (4, 3)):
    opts = [[x << (v + 1) for x in range(2 ** (m + n - v - 1))] for v in range(m)]
    c = 0
    mx = 0
    for inn in itertools.product(*opts):
        c += 1
        mx = max(mx, kraft(m, n, inn))
    print('kraft', m, n, c, round(mx, 6))
# sets of q = 1, 2, 3 leaves on random digraphs, cycles included: largest count against the bound
random.seed(2)
worst = {}
kr = 0
for it in range(60000):
    m = random.randint(2, 8)
    n = random.randint(2, 8)
    p = random.choice((0.15, 0.25, 0.4))
    inn = [
        sum(1 << u for u in range(m + n) if u != v and (u > v or random.random() < 0.2) and random.random() < p)
        for v in range(m)
    ]
    best = {}
    for R in range(1, 2**m, 2):
        seen = 1
        st = [0]
        while st:
            v = st.pop()
            x = inn[v] & R & ~seen
            seen |= x
            while x:
                lb = x & -x
                st.append(lb.bit_length() - 1)
                x ^= lb
        if seen != R:
            continue
        N = 0
        for v in range(m):
            if R >> v & 1:
                N |= inn[v]
        N &= ~R
        f = bin(N).count('1')
        Ls = [i for i in range(n) if N >> (m + i) & 1]
        for q in (1, 2, 3):
            for Q in itertools.combinations(Ls, q):
                best[Q] = min(best.get(Q, 99), f - q)
    kr = max(kr, sum(2.0**-d for Q, d in best.items() if len(Q) == 1))
    for q in (1, 2, 3):
        for D in range(5):
            c = sum(1 for Q, d in best.items() if len(Q) == q and d <= D)
            worst[q, D] = max(worst.get((q, D), 0), c)
print('kraft', kr, {k: (v, 2 ** (k[1] + k[0] - 1) * comb(k[1] + k[0] - 1, k[0] - 1) / k[0]) for k, v in worst.items()})


# exact count of q-sets that open with at most D digests in a balanced tree with a cap of n0
def tree(n0, h, q, Dm=200):
    import numpy as np

    c = np.zeros((q + 1, Dm), dtype=object)
    c[1][0] = 1

    def conv(a, b):
        o = np.zeros((q + 1, Dm), dtype=object)
        for i in range(q + 1):
            for j in range(q + 1 - i):
                if a[i].any() and b[j].any():
                    o[i + j] += np.convolve(a[i], b[j])[:Dm]
        return o

    def one(c):
        d = c.copy()
        d[0] = 0
        d[0][1] = 1
        return d

    for _ in range(h):
        d = one(c)
        c = conv(d, d)
        c[0] = 0
    d = one(c)
    r = d
    for _ in range(n0 - 1):
        r = conv(r, d)
    return np.cumsum(r[q])


for n0, h, q, D in ((7, 22, 6, 77), (7, 22, 6, 88), (5, 29, 4, 81), (6, 34, 3, 80)):
    t = tree(n0, h, q)
    print(
        q,
        D,
        'log count tree',
        round(log2(t[D]), 1),
        'Xi',
        round(D + q - 1 + log2(comb(D + q - 1, q - 1) / q), 1),
        'all',
        round(log2(t[-1]), 1),
    )


# least D from Theorem 3(iii) with a = K, and from the second bound of Theorem 5 with D digests and q symbols always
# read
def least3(s, q, a):
    D = 0
    while D + q - 1 + log2(comb(D + q - 1, q - 1) / q) - log2(a // q) < s:
        D += 1
    return D


for s, q, K in ((99.5, 6, 107), (93.8, 4, 75), (87.5, 3, 56), (99.5, 30, 107), (108, 30, 104), (108, 30, 2**15)):
    print('s', s, 'q', q, 'K', K, 'Theorem 3(iii)', least3(s, q, K), 'Theorem 5', ceil((s - 1) / 2 - s * q / K))
