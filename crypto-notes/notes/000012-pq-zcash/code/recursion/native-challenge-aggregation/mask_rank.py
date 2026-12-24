# Toy rank check of the masks in the row sumcheck, the folded row and the opened columns, with 9 and with 6 weighted pad
# columns. K=GF(2^8), F=K[y]/(y^3+y+1).
import random

random.seed(1)


def km(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
        if a & 256:
            a ^= 0x11B
    return r


T = [[km(a, b) for b in range(256)] for a in range(256)]
inv = [0] + [T[a].index(1) for a in range(1, 256)]


def fm(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] ^= T[a[i]][b[j]]
    return (c[0] ^ c[3], c[1] ^ c[3] ^ c[4], c[2] ^ c[4])


fa = lambda a, b: tuple(x ^ y for x, y in zip(a, b))
k2 = lambda a: (a, 0, 0)
Y = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def lag(P, i, x):
    r = (1, 0, 0)
    for j, p in enumerate(P):
        if j != i:
            r = fm(r, fm(fa(x, k2(p)), k2(inv[p ^ P[i]])))
    return r


def rank(M):
    M = [r[:] for r in M]
    n = 0
    for c in range(len(M[0])):
        p = next((i for i in range(n, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[n], M[p] = M[p], M[n]
        s = inv[M[n][c]]
        M[n] = [T[s][x] for x in M[n]]
        for i in range(n + 1, len(M)):
            if M[i][c]:
                t = T[M[i][c]]
                M[i] = [x ^ t[y] for x, y in zip(M[i], M[n])]
        n += 1
    return n


rf = lambda: tuple(random.randrange(256) for _ in range(3))


def nk():
    while 1:
        v = rf()
        if v[1] or v[2]:
            return v


def pw(x, s):
    r = (1, 0, 0)
    for _ in range(s):
        r = fm(r, x)
    return r


def ranks(npad, m=7, M=8, k=16, t=3):
    ku = k - t - 9
    r, ka = nk(), nk()
    X = random.sample(range(32, 256), t)
    R = list(range(M))
    H = list(range(k))
    mu = [
        [
            (
                rf()
                if c < ku and w < m - 3
                else (
                    fm(ka, fm(Y[(c - ku) % 3], pw(k2(w), [0, m - 3, M - 1][(c - ku) // 3])))
                    if ku <= c < ku + npad
                    else (0, 0, 0)
                )
            )
            for w in R
        ]
        for c in H
    ]

    def view(c, w):
        v = []
        for x in range(2 * M):
            s = (0, 0, 0)
            for u in R:
                s = fa(s, fm(mu[c][u], lag(R, u, k2(x))))
            v += fm(s, lag(R, w, k2(x)))
        for d in H:
            v += lag(R, w, r) if d == c else (0, 0, 0)
        for x in X:
            v += [lag(H, c, k2(x))[0] if u == w else 0 for u in range(m)]
        return v

    # the row sum is part of the view and is fixed to zero, so its 3 dimensions over K are subtracted from both ranks
    a = [view(c, w) for c in H for w in range(m) if c >= ku or w >= m - 3]
    b = a + [view(c, w) for c in range(ku) for w in range(m - 3)]
    return rank(a) - 3, rank(b) - 3, 3 * (M + m - 1) + 3 * k + t * m - 12 - 3 * t


for _ in range(5):
    print('(mask rank, mask+witness rank, expected)  9 pads', ranks(9), ' 6 pads', ranks(6))
