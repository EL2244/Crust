# masked leaves hide for any h: 3 columns over GF(2)^2, one opened; hostile h; Fiat-Shamir coin from the three leaves;
# exact laws
import numpy as np, itertools

rng = np.random.default_rng(3)
nb = 2
R = 6


def law(h, M, m0, y):
    p = np.zeros(4)
    [p.__setitem__(h[r, y ^ M[r] ^ m0], p[h[r, y ^ M[r] ^ m0]] + 2.0**-R) for r in range(2**R)]
    return p


def toep(x):
    mu = [x >> i & 1 for i in range(R + nb - 1)]
    return [
        sum((sum(mu[i - j + R - 1] * (r >> j & 1) for j in range(R)) & 1) << i for i in range(nb)) for r in range(2**R)
    ]


mul = lambda a, b: [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]][a][b]
for kind in ('leak', 'random', 'skew'):
    for masked in (1, 0):
        c2 = d2 = 0
        N = 512
        h = {
            'leak': np.tile(np.arange(4), (2**R, 1)),
            'random': rng.integers(4, size=(2**R, 4)),
            'skew': np.where(rng.random((2**R, 4)) < 0.9, 0, np.tile(np.arange(4), (2**R, 1))),
        }[kind]
        mu0 = np.bincount(h.ravel(), minlength=4) / h.size
        for x in range(N):
            M, m0 = (toep(x >> 2), x & 3) if masked else ([0] * 2**R, 0)
            L = [law(h, M, m0, y) for y in range(4)]
            c2 += np.mean([np.sum((l - mu0)[mu0 > 0] ** 2 / mu0[mu0 > 0]) for l in L]) / N
            G = rng.integers(3, size=(4, 4, 4))
            P = []
            # column p = sk + mask*(p+1); shown: leaves, opened column (its salt's law is fixed by column and leaf)
            for sk in (0, 1):
                p = np.zeros((4, 4, 4, 4))
                for ma in range(4):
                    col = [sk ^ mul(ma, q + 1) for q in range(3)]
                    for lv in itertools.product(range(4), repeat=3):
                        p[lv + (col[G[lv]],)] += L[col[0]][lv[0]] * L[col[1]][lv[1]] * L[col[2]][lv[2]] / 4
                P.append(p)
            d2 += np.sum((np.sqrt(P[0]) - np.sqrt(P[1])) ** 2) / N
        print(
            kind,
            "masked" if masked else "plain salt",
            "mean chi2 %.4f (bound %.4f), mean d^2 %.4f (bound %.4f)"
            % (c2, 2.0 ** (2 - R), d2, 4 * 2 * 2.0 ** (2 - R)),
        )
