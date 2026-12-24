# calls per link for Merkle trees (Lemma 11 and Proposition 2), and a check of the cell norm of Lemma 8
import math, numpy as np
from math import log2, lgamma, comb

lc = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / math.log(2)


# -log2 of the bound of Lemma 11: t paths through c of M nodes, a fraction f of the leaves
def clustered(M, c, t, f):
    return -max(sum(log2((m - i) / (M - i)) for i in range(c)) + t * log2(M * f / m) for m in range(c, M + 1))


# W lists the nodes of each level, root to leaves; the paths must all end among "agree" leaves
def calls(W, agree, need, extra=0):
    d = len(W) - 1
    f = agree / W[-1]
    t0 = math.ceil(need / -log2(f))
    plain = min(sum(W[:lev]) + t0 * (d + 1 - lev) for lev in range(1, d)) + extra
    best = (plain,)
    for lev in range(1, 6):
        for t in range(t0, t0 + 4):
            for c in range(math.ceil(t / 2), min(W[lev], t) + 1):
                x = clustered(W[lev], c, t, f)
                if x >= need:
                    best = min(best, (sum(W[:lev]) + c + t * (d - lev) + extra, W[lev], c, t, round(x, 2)))
                    break
    return (plain, t0), best


def show(name, W, agree, extra=0):
    print(
        name,
        'nodes',
        sum(W),
        'bits per path %.3f' % log2(W[-1] / agree),
        *[calls(W, agree, n, extra) for n in (112, 128)],
    )


print(
    'for 112 and 128 bits: (calls, paths) with independent paths, (calls, nodes in the level, nodes drawn, paths, bits) with clustered ones'
)
T3 = [3**i for i in range(12)]
N = T3[-1]
k = 2**21
show('fan-in 3, honest root', T3, 8191 // 3)
show('fan-in 6, fixed set', [1] + [4 * 6**i for i in range(7)], 8191 // 3)
show('fan-in 4, keyed', [4**i for i in range(10)], 8191 // 2)
m = next(m for m in range(2731, 4000) if 768 * m - k - lc(N, m) >= 60)
print('uniform code: m', m, 'log2 list %.2f' % log2((768 * N + 200) / 60))
show('pinned root, uniform code', T3, m - 1, 2)
# folded Reed-Solomon: s variables, multiplicity r, list below q^s
lq = 24
f = 768 // lq
kk = -(-k // lq)
r = 2000
assert N * f < 2**lq - 1
for s in range(2, 8):
    D = r
    while kk * comb(D + s, s + 1) <= N * (f - s + 1) * comb(r + s, s + 1):
        D += 1
    m = D * kk // ((f - s + 1) * r) + 1
    assert D < 2**lq
    print('s', s, 'D', D, 'm', m, 'log2 list', s * lq, 'log2 pin term / T', 2 * s * lq + 21 - 522)
    show('pinned root, folded code', T3, m - 1, 2)
# larger trees
show('fan-in 3, 3^14 leaves', [3**i for i in range(15)], 8191 // 3)
show('fan-in 6, 6^19 leaves', [6**i for i in range(20)], 8191 // 3)
show('fan-in 4, keyed, 4^62 leaves', [4**i for i in range(63)], 8191 // 2)
show('fan-in 3, 3^78 leaves', [3**i for i in range(79)], 8191 // 3)
# Lemma 11 against random uneven spreads, for 5 paths through 3 of 6 nodes
from itertools import permutations

g = np.random.default_rng(2)
P = np.array(list(permutations(range(6), 3)))
worst = 0
for _ in range(20000):
    x = g.random(6) ** g.uniform(0.1, 4) * (g.random(6) < 0.8)
    if x.sum() > 0:
        worst = max(worst, (x[P[:, 0]] ** 2 * x[P[:, 1]] ** 2 * x[P[:, 2]]).mean() / 2 ** -clustered(6, 3, 5, x.mean()))
print('largest ratio of an uneven spread to the bound %.4f' % worst)
rng = np.random.default_rng(1)
w = 0
for _ in range(200):
    tau = int(rng.integers(1, 5))
    Y = 2**tau
    x = 1 + rng.exponential(3)
    y = rng.random()
    v = np.r_[-np.ones(Y) / Y**0.5, 1]
    F = np.eye(Y + 1) - np.outer(v, v)
    P1 = np.zeros((Y + 1, Y + 1))
    P1[0, 0] = 1
    P = F @ P1 @ F
    n = np.linalg.norm((np.eye(Y + 1) + (x - 1) * P) @ (np.eye(Y + 1) + (y - 1) * P1), 2)
    t = x * x + y * y + (x * x - 1) * (y * y - 1) * (1 - 1 / Y) ** 2
    w = max(w, abs(n * n - (t + (t * t - 4 * x * x * y * y) ** 0.5) / 2) / n**2)
print('cell norm max rel err below 1e-12', w < 1e-12)
