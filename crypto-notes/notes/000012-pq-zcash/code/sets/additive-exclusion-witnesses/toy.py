# Toy instance of the chain for birth and absence (Theorem 2(iii) and (iv)). It tests completeness only:
# the chain for the epochs before birth, and a repeated commitment under a second key.
import random

random.seed(5)
r, k, g = 2, 9, 8
q = g**k - 1  # odd modulus
m = r * k


def dig(x):
    x %= q
    if x > q // 2:
        x -= q
    s = 1 if x >= 0 else -1
    x = abs(x)
    o = []
    for i in range(k):
        d = x % g
        if d > g // 2 and i < k - 1:
            d -= g
        x = (x - d) // g
        o.append(s * d)
    assert x == 0
    return o


def Gi(v):
    return [d for x in v for d in dig(x)]


def G(v):
    return [sum(v[i * k + j] * g**j for j in range(k)) % q for i in range(r)]


B = [[random.randrange(q) for _ in range(2 * m)] for _ in range(r)]


def mv(M, v):
    return [sum(a * b for a, b in zip(row, v)) % q for row in M]


# matrix labels as list of columns (each in Z_q^r)
def node(Y0, Y1):
    V = [Gi(a) + Gi(b) for a, b in zip(Y0, Y1)]
    return [mv(B, c) for c in V], V


def app(V, w):
    return [sum(V[c][i] * w[c] for c in range(len(w))) for i in range(len(V[0]))]


def appq(Y, w):
    return [sum(Y[c][i] * w[c] for c in range(len(w))) % q for i in range(r)]


n, Q, D, tau = 5, 4, 4, 2
T = 2**tau
a_ = {(e, j): [random.randrange(Q) for _ in range(n)] for e in range(T) for j in range(D)}
F = lambda s, e: tuple(int(sum(x * y for x, y in zip(a_[e, j], s)) % Q >= Q // 2) for j in range(D))
Gc = [G([int(i == c) for i in range(m)]) for c in range(m)]
Z = [[0] * r] * m
sink = [Gc + Z, Z + Gc]
prog = {}
for e in range(T):
    for j in range(D):
        lab = {t: sink[int(t >= Q // 2)] for t in range(Q)}
        Vs = [None] * n
        for l in range(n - 1, -1, -1):
            nl = {}
            vv = {}
            for t in range(Q):
                nl[t], vv[t] = node(lab[t], lab[(t + a_[e, j][l]) % Q])
            lab = nl
            Vs[l] = vv
        prog[e, j] = (lab[0], Vs)
i1, i2, z0 = [1, 0], [0, 1], [0, 0]


def trie(S, key, leaf, p=()):
    sub = [x for x in S if x[: len(p)] == p]
    if not sub:
        return z0, {}
    if len(p) == D:
        return leaf, {}
    c0, w0 = trie(S, key, leaf, p + (0,))
    c1, w1 = trie(S, key, leaf, p + (1,))
    w = Gi(c0) + Gi(c1)
    return key(len(p), w), {**w0, **w1, p: w}


def lift(s, e, ws, x):
    ch = []
    for j in range(D):
        w = ws.get(x[:j], [0] * (2 * m))
        t = 0
        for l in range(n):
            ch.append(app(prog[e, j][1][l][t], w))
            t = (t + a_[e, j][l] * s[l]) % Q
    return ch


def pull(z, L):
    ch = []
    for _ in range(L):
        v = Gi(z) + Gi(z)
        ch.insert(0, v)
        z = mv(B, v)
    return z, ch


bits = lambda a: [(a >> (tau - 1 - i)) & 1 for i in range(tau)]


def top(f, z, a):  # full tree over tau bits, leaf z if f(leaf)
    def rec(p):
        if len(p) == tau:
            return (z if f(int(''.join(map(str, p)), 2)) else z0), {}
        c0, w0 = rec(p + (0,))
        c1, w1 = rec(p + (1,))
        w = Gi(c0) + Gi(c1)
        return mv(B, w), {**w0, **w1, p: w}

    c, w = rec(())
    return c, [w[tuple(bits(a)[:i])] for i in range(tau)]


add = lambda u, v: [x + y for x, y in zip(u, v)]


def word(s, a, cm, b, S, Sp):
    L = tau + D + D * n
    W = [[0] * (2 * m) for _ in range(L)]
    P = z0
    zl, chl = pull(i2, D * n)
    for e in range(b + 1):
        d, ws = trie(S[e], lambda j, w: appq(prog[e, j][0], w), i1)
        z, ch = pull(d, D)
        c, tp = top(lambda y: y <= e, z, a)
        P = [(x + y) % q for x, y in zip(P, c)]
        seg = tp + ((ch + lift(s, e, ws, F(s, e))) if a <= e else [])
        c2, ws2 = trie(Sp[e], lambda j, w: mv(B, w), zl)
        c, tp = top(lambda y: y == e, c2, a)
        P = [(x + y) % q for x, y in zip(P, c)]
        seg2 = tp + (
            ([ws2.get(cm[:j], [0] * (2 * m)) for j in range(D)] + (chl if cm in Sp[e] else [])) if a == e else []
        )
        for sg in (seg, seg2):
            for i, v in enumerate(sg):
                W[i] = add(W[i], v)
    return P, W


def check(P, W, rd):
    if len(W) != len(rd) or mv(B, W[0]) != P:
        return None
    for l in range(len(W) - 1):
        if mv(B, W[l + 1]) != G(W[l][rd[l] * m : (rd[l] + 1) * m]):
            return None
    return G(W[-1][rd[-1] * m : (rd[-1] + 1) * m])


rw = lambda: tuple(random.randrange(2) for _ in range(D))
ok = 0
ok2 = 0
t2 = 0
for it in range(20):
    s = [random.randrange(2) for _ in range(n)]
    cm = rw()
    a = random.randrange(1, T)
    S = [{rw() for _ in range(4)} for e in range(T)]
    Sp = [{rw()} for e in range(T)]
    P, W = word(s, a, cm, a - 1, S, Sp)
    ok += (
        check(P, W[:tau], bits(a)) == [0, 0]
        and all(x == 0 for v in W[tau:] for x in v)
        and max(abs(x) for v in W for x in v) <= a * g
    )
    # second copy with its own key
    s2 = [random.randrange(2) for _ in range(n)]
    S = [{x for x in {rw() for _ in range(3)} if x != F(s2, e)} for e in range(T)]
    if F(s, 2) == F(s2, 2):
        continue
    t2 += 1
    Sp[0].add(cm)
    Sp[1].add(cm)
    S[2].add(F(s, 2))
    P, W = word(s2, 1, cm, 3, S, Sp)
    ok2 += check(P, W, bits(1) + list(cm) + s2 * D) == [0, 1]
print('prefix chain', ok, '/20; second copy live', ok2, '/', t2)
