# hash_weights.py: the verifier's step for the hash of Lemma 5 (Section 5 of the page), over GF(2^16), against the
# definition.
# It applies the merged naming equations to the vector y (x) h of cells, and counts products per point of the hash's
# domain.
import random

random.seed(1)
M = 1 << 16
ex = [0] * (2 * M)
lg = [0] * M
x = 1
for i in range(M - 1):
    ex[i] = ex[i + M - 1] = x
    lg[x] = i
    x <<= 1
    x ^= 0x1100B * (x >> 16)
mul = lambda a, b: ex[lg[a] + lg[b]] if a and b else 0
cb = [1]
# Cantor basis, so s_b(om(x)) = om(x >> b)
while len(cb) < 16:
    cb.append(next(z for z in range(M) if mul(z, z) ^ z == cb[-1]))


def om(x):
    r = 0
    for b in range(16):
        r ^= cb[b] * (x >> b & 1)
    return r


def basis(x, n, sc=None):  # P_I(om(x)) for I < n, bit b scaled by sc[b]
    o = [1]
    b = 0
    while len(o) < n:
        s = mul(om(x >> b), sc[b] if sc else 1)
        o += [mul(v, s) for v in o]
        b += 1
    return o[:n]


def dot(a, b):
    r = 0
    for u, v in zip(a, b):
        r ^= mul(u, v)
    return r


cnt = 0


def cm(a, b):
    global cnt
    cnt += 1
    return mul(a, b)


def descend(Q, P, w, cut, L):
    """Q: whole blocks of 2^L indices, P: the block that is cut at index cut, both on the points x >> L; w[b] = weights of bit b"""
    for b in range(L - 1, -1, -1):
        w0, w1 = w[b]
        live = cut & (2 << b) - 1
        P0 = [cm(p, w0) for p in P] if live else None
        q = []
        p = []
        for z in range(2 * len(Q)):
            s = mul(w1, om(z))  # additive in z: sums of 16 stored values
            q.append(cm(Q[z // 2], w0 ^ s) ^ (P0[z // 2] if cut >> b & 1 else 0))
            if cut & (1 << b) - 1:
                p.append(cm(P[z // 2], s) if cut >> b & 1 else P0[z // 2])
        Q, P = q, p
    return Q


R = lambda: random.randrange(1, M)
for L, N, tau, beta in ((5, 700, 90, 1), (5, 701, 93, 2), (6, 1500, 203, 3), (6, 1500, 204, 3), (7, 2047, 255, 2)):
    n = -(-(N + tau - 1) >> L) << L
    H = -(-N >> L)
    T = (tau - 1).bit_length()
    r = [R() for _ in range(L)]
    h = [R() for _ in range(H)] + [0]
    g = [R() for _ in range(T)]
    sc = [R() for _ in range(16)]
    K = [[R() for _ in range(n)] for _ in range(beta)]
    pw = lambda i: [ex[lg[s] * i % (M - 1)] for s in sc]
    eq = lambda v: [1] if not v else [mul(a, 1 ^ v[-1]) for a in eq(v[:-1])] + [mul(a, v[-1]) for a in eq(v[:-1])]
    c = [mul(a, b) for b in h for a in eq(r)][:N]
    G = eq(g)[:tau]
    want = 0
    for x in range(n):
        s = 0
        for i in range(beta):
            s ^= mul(K[i][x], dot(c, basis(x, N, pw(i))))
        want ^= mul(dot(G, basis(x, tau)), s)
    cnt = 0
    S = [0] * n
    q = N >> L
    for i in range(beta):
        # the short polynomial, on n / 2^L points: one small transform, not counted
        p = pw(i)
        B = [basis(y, H + 1, p[L:]) for y in range(n >> L)]
        v = descend(
            [dot(h[:q], b) for b in B],
            [mul(h[q], b[q]) for b in B],
            [(1 ^ r[b], mul(r[b], p[b])) for b in range(L)],
            N & (1 << L) - 1,
            L,
        )
        S = [a ^ cm(k, u) for a, k, u in zip(S, K[i], v)]
    m = -(-n >> T)
    full = tau == 1 << T
    v = descend([int(full)] * m, [1] * m, [(1 ^ g[b], g[b]) for b in range(T)], tau & (1 << T) - 1, T)
    got = 0
    for a, u in zip(S, v):
        got ^= cm(a, u)
    print(
        'N',
        N,
        'tau',
        tau,
        'beta',
        beta,
        'points',
        n,
        'equal',
        got == want,
        'products / ((beta+1) points) %.2f' % (cnt / (beta + 1) / n),
    )
