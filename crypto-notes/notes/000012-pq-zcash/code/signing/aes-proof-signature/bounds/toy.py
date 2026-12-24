# Small cases of four results, in the order printed:
#   Theorem 2: the pad row's map has rank 2 kappa, for every rho and up to 30 choices of gamma, in fields of 2, 4 and 8
#   elements;
#   Lemma 3(a): a Hankel matrix times a nonzero vector is uniform, over the field of 4 elements;
#   Lemma 1: the two gate equations, on all pairs of bytes;
#   Lemma 4: the inequality, for one inverter on one random cipher with 4-bit blocks.
import random
from collections import Counter
from functools import reduce
from itertools import product
from operator import xor


def field(n, poly):
    """Product and table of inverses in the field of 2^n elements."""

    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >> n:
                a ^= poly
        return r

    return mul, {a: b for a in range(1, 1 << n) for b in range(1, 1 << n) if mul(a, b) == 1}


def rank(M, mul, inv):
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = mul(M[i][c], inv[M[r][c]])
            M[i] = [x ^ mul(f, y) for x, y in zip(M[i], M[r])]
        r += 1
    return r


def pad_row_map(gamma, rho, mul):
    """Row j0: the change in c' and in the T_i[0], T_i[2] when entry j0 of the pad row changes by 1 and V is fixed."""
    kappa = len(gamma)
    at_rho = reduce(xor, map(mul, gamma, rho))
    weight = [reduce(xor, (g for i, g in enumerate(gamma) if j >> i & 1), at_rho) for j in range(1 << kappa)]
    M = []
    for j0 in range(1 << kappa):
        a, t, row = weight, [int(j == j0) for j in range(1 << kappa)], [weight[j0]]
        for r in rho:
            pairs = range(0, len(a), 2)
            row.append(reduce(xor, (mul(a[j], t[j]) for j in pairs)))
            row.append(reduce(xor, (mul(a[j] ^ a[j + 1], t[j] ^ t[j + 1]) for j in pairs)))
            a, t = ([x[j] ^ mul(r, x[j] ^ x[j + 1]) for j in pairs] for x in (a, t))
        M.append(row)
    return M


for n, poly, kappas in ((1, 3, (1, 2, 3, 4)), (2, 7, (1, 2, 3, 4)), (3, 11, (1, 2, 3))):
    mul, inv = field(n, poly)
    for kappa in kappas:
        gammas = list(product(range(1, 1 << n), repeat=kappa))
        random.seed(1)
        random.shuffle(gammas)
        ranks = [
            rank(pad_row_map(g, rho, mul), mul, inv)
            for g in gammas[:30]
            for rho in product(range(1 << n), repeat=kappa)
        ]
        print(
            'GF(2^%d) kappa %d: %d cases, %d with rank != 2 kappa'
            % (n, kappa, len(ranks), sum(r != 2 * kappa for r in ranks))
        )

mul, _ = field(2, 7)
uniform = 1
for v in product(range(4), repeat=3):
    if any(v):
        images = Counter(
            tuple(mul(G[e], v[0]) ^ mul(G[e + 1], v[1]) ^ mul(G[e + 2], v[2]) for e in range(3))
            for G in product(range(4), repeat=5)
        )
        uniform &= len(images) == 64 and set(images.values()) == {16}
print('hankel uniform', uniform)

mul, inv = field(8, 0x11B)
root = {mul(a, a): a for a in range(256)}
print(
    'gate',
    all(
        (mul(x, root[y]) == root[x] and mul(x, mul(y, y)) == y) == (y == inv.get(x, 0))
        for x in range(256)
        for y in range(256)
    ),
)

b = 4
random.seed(2)
E = [random.sample(range(16), 16) for _ in range(256)]  # the cipher: 256 keys, 16 blocks
F = [(e[0], e[1]) for e in E]
preimages = {}
for z, y in enumerate(F):
    preimages.setdefault(y, []).append(z)
inverter = {y: random.choice(p) for y, p in preimages.items() if random.random() < 0.6}
success = sum(y in inverter for y in F) / 256
mean = len(inverter) / 240  # over pairs of distinct blocks
d3 = sum(y in inverter and E[inverter[y]][2] == E[z][2] for z, y in enumerate(F)) / 256 - mean / 14
print('three points', success, '<=', success - mean + d3 / (1 - 2 ** (2 - b)))
