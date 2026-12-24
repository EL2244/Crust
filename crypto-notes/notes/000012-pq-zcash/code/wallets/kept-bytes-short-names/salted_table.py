# Toy runs of the post-salted table with hashed salts, tickets and keys (a hash plays the oracles).
import hashlib, random
from math import log2, sqrt

random.seed(2)


def H(*a):
    return int.from_bytes(hashlib.blake2b(repr(a).encode(), digest_size=8).digest(), 'big')


def keys(s, L, m):
    return {H('R', s, t) & m for t in L}


def one(n, b, T, q, r):  # one table, free groups, two hits wanted; all oracle calls counted
    m = (n << b) - 1
    L = [('L', r, j) for j in range(n)]
    s = H('s', r, L)
    K = keys(s, L, m)
    u = n + 1
    G = 0
    while u < q:
        G += 1
        u += 2
        if H('R', s, H('t', r, G, 0)) & m in K:
            for i in range(1, T):
                u += 2
                if u <= q and H('R', s, H('t', r, G, i)) & m in K:
                    return 1
    return 0


for n, b, T, q in ((16, 7, 8, 600), (64, 8, 16, 1500), (64, 8, 4, 4000)):
    N = 1500
    print(
        'one table',
        n,
        b,
        T,
        q,
        'win %.3f  bound %.3f' % (sum(one(n, b, T, q, (n, T, r)) for r in range(N)) / N, (q + 2) * (T - 1) / 4**b),
    )


def resalt(n, b, tk, r):  # free salt: evaluate all the listed keys and the given tickets
    m = (n << b) - 1
    L = [('L', r, j) for j in range(n)]
    c = u = 0
    while True:
        c += 1
        s = H('s', r, c)
        K = keys(s, L, m)
        u += 1 + n
        for t in tk:
            u += 1
            if H('R', s, t) & m in K:
                return u, t


for n, b, T in ((256, 8, 8), (1024, 8, 8), (1024, 10, 8)):
    w1 = []
    w2 = []
    y = round(sqrt(n / T))
    m = (n << b) - 1
    for r in range(40):
        tk = [H('t', r, n, b, i) for i in range(T)]
        a, t = resalt(n, b, tk, (r, n, b, 1))
        tk.remove(t)
        w1.append(a + resalt(n, b, tk, (r, n, b, 2))[0])
        # the first table is already kept
        s = H('s', r, n, b)
        K = keys(s, [('M', r, j) for j in range(n)], m)
        u = 0
        G = 0
        tk = []
        while len(tk) < y * (T - 1):
            G += 1
            u += 1
            if H('R', s, H('t', r, G, 0)) & m in K:
                tk += [H('t', r, G, i) for i in range(1, T)]
        w2.append(u + resalt(n, b, tk, (r, n, b, 3))[0])
    print(
        'two tables',
        n,
        b,
        T,
        'log2 key and salt queries: fixed group %.1f (estimate %.1f), free groups %.1f (estimate %.1f)'
        % (log2(sum(w1) / 40), b + log2(n / T) + 1, log2(sum(w2) / 40), b + 1 + log2(n / T) / 2),
    )
