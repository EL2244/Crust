# Row carry over GF(2^16) with ideal oracles: completeness, forgeries without a rule, pass rates of cheats.
import random, itertools, math

Q = 1 << 16
E = [0] * (2 * Q)
Lg = [0] * Q
x = 1
for i in range(Q - 1):
    E[i] = x
    Lg[x] = i
    x <<= 1
    if x & Q:
        x ^= 0x1100B
for i in range(Q - 1, 2 * Q):
    E[i] = E[i - Q + 1]
mu = lambda a, b: E[Lg[a] + Lg[b]] if a and b else 0
inv = lambda a: E[Q - 1 - Lg[a]]


def tr(a):
    s = 0
    for _ in range(16):
        s ^= a
        a = mu(a, a)
    return s


AS = {}
for u in range(Q):
    AS[mu(u, u) ^ u] = u
c1 = next(a for a in range(Q) if tr(a))


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pa(*A):
    c = [0] * max(map(len, A))
    for a in A:
        for i, v in enumerate(a):
            c[i] ^= v
    return trim(c)


def pm(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] ^= mu(u, v)
    return trim(c)


def dv(a, b):
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    ib = inv(b[-1])
    for i in range(len(q) - 1, -1, -1):
        q[i] = mu(a[i + len(b) - 1], ib)
        for j, v in enumerate(b):
            a[i + j] ^= mu(q[i], v)
    return trim(q), trim(a)


def pe(a, x):
    s = 0
    for v in reversed(a):
        s = mu(s, x) ^ v
    return s


def fS(S):
    c = [1]
    for e in S:
        c = pm(c, [e, 1])
    return c


w = [fS(range(2**j)) for j in range(6)]


def toB(p, k):
    if k == 1:
        assert len(p) <= 1
        return [p[0] if p else 0]
    q, r = dv(p, w[int(math.log2(k)) - 1])
    return toB(r, k // 2) + toB(q, k // 2)


def frB(c):
    if len(c) == 1:
        return trim(c)
    h = len(c) // 2
    return pa(frB(c[:h]), pm(w[int(math.log2(h))], frB(c[h:])))


from functools import lru_cache


@lru_cache(None)
def B(x, k):
    v = [1]
    j = 0
    while len(v) < k:
        t = pe(w[j], x)
        v = v + [mu(t, a) for a in v]
        j += 1
    return tuple(v)


def d1(a, b):
    s = 0
    for u, v in zip(a, b):
        s ^= mu(u, v)
    return s


def dot(A, C):
    s = 0
    for a, b in zip(A, C):
        s ^= d1(a, b)
    return s


fold = lambda M, r: [[a ^ mu(r, a ^ b) for a, b in zip(M[2 * i], M[2 * i + 1])] for i in range(len(M) // 2)]


def rp(O, G):
    h0 = h2 = h1 = 0
    for i in range(len(O) // 2):
        a, c = O[2 * i], G[2 * i]
        b = [u ^ v for u, v in zip(a, O[2 * i + 1])]
        d = [u ^ v for u, v in zip(c, G[2 * i + 1])]
        h0 ^= d1(a, c)
        h1 ^= d1(a, d) ^ d1(b, c)
        h2 ^= d1(b, d)
    return [h0, h1, h2]


pad = lambda M: M + [[0] * len(M[0])] * (2 ** math.ceil(math.log2(len(M))) - len(M))
enc = lambda M, n: [[d1(r, B(x, len(r))) for x in range(n)] for r in M]
R = lambda: random.randrange(Q)


def batch(cl, g, m, k):
    O = [[0] * k for _ in range(m)]
    s = 0
    p = 1
    for parts, sg in cl:
        for i, vec in parts:
            for j, v in enumerate(vec):
                O[i][j] ^= mu(p, v)
        s ^= mu(p, sg)
        p = mu(p, g)
    return O, s


def eqv(u):
    v = [1]
    for r in u:
        v = [mu(a, 1 ^ r) for a in v] + [mu(a, r) for a in v]
    return v


k = 8
n = 64
k0 = 16
n0 = 64


def sc(O, s, G, r, lie):
    h = rp(O, G)
    if lie:
        h[1] ^= h[1] ^ h[2] ^ s
    if h[1] ^ h[2] != s:
        return None
    return fold(O, r), pe(h, r), fold(G, r)


# ops: (name,L,R,outs...) ; L,R index rows of stacked padded N ; outs index Y
def step(ch, Y, halved, ops, t, lie=False, a=1, tri=()):
    T = [[R() for _ in range(k0)] for _ in range(3)]
    W0 = pad(enc(T, n0))
    T = pad(T)
    om = [R() for _ in range(k0)]
    g = R()
    O0, s0 = batch([([(1, om)], d1(T[1], om))], g, len(T), k0)
    N = []
    W = []
    cl = []
    for c in ch:
        if c['u'] is not None:
            e = eqv(c['u'])
            cl.append(([(len(N) + i, e[i * k : (i + 1) * k]) for i in range(len(c['M']))], c['v']))
        N += c['M']
        W += c['W']
    for i, xs, ys in tri:
        cl.append(([(i, B(xs, k))], ys))
    st = [[O0, s0, T, [W0]]]
    if ch:
        N = pad(N)
        W = pad(W)
        st.append([*batch(cl, g, len(N), k), N, [W]])
    while any(len(s[2]) > 1 for s in st):
        r = R()
        for s in st:
            if len(s[2]) > 1:
                o = sc(s[0], s[1], s[2], r, lie)
                if not o:
                    return None
                s[0:3] = o
                s[3].append(fold(s[3][-1], r))
    g0 = st[0][2][0]
    M = [g0[:k], g0[k:], st[1][2][0] if ch else [0] * k] + Y
    real = len(M)
    W2 = pad(enc(M, n))
    M = pad(M)
    z = R()
    F = [([(0, st[0][0][0][:k]), (1, st[0][0][0][k:])], st[0][1])]
    if ch:
        F.append(([(2, st[1][0][0])], st[1][1]))
    pin = {}
    for i in range(real):
        if i - 3 in halved:
            b = list(B(z, k // 2))
            Z = [0] * (k // 2)
            pin[i] = (d1(M[i], b + Z), d1(M[i], Z + b))
            F += [([(i, b + Z)], pin[i][0]), ([(i, Z + b)], pin[i][1])]
        else:
            pin[i] = d1(M[i], B(z, k))
            F.append(([(i, B(z, k))], pin[i]))
    for op in ops:
        if op[0] == 'base' and pin[3 + op[2]] != pe(fS(op[1]), z):
            return None
        if op[0] == 'p1':
            for b in (0, 1):
                P, P2 = pin[3 + op[5 + b]]
                if pin[3 + op[3 + b]] != mu(P, P) ^ mu(P, P2) ^ mu(mu(a, z) ^ (c1 if b else 0), mu(P2, P2)):
                    return None
        if op[0] == 'evO':
            F.append(([(3 + op[1], B(op[2], k))], op[3]))
    for _ in range(t):
        x = random.randrange(n0)
        b = B(x, k0)
        F.append(([(0, b[:k]), (1, b[k:])], st[0][3][-1][0][x]))
        if not ch:
            continue
        x = random.randrange(n)
        b = B(x, k)
        F.append(([(2, b)], st[1][3][-1][0][x]))
        for op in ops:
            if op[0] in ('base', 'evO'):
                continue
            l = W[op[1]][x]
            r = W[op[2]][x] if op[2] is not None else 1
            if op[0] == 'U':
                F.append(([(3 + op[3], b)], mu(l, r)))
            if op[0] == 'D':
                F.append(([(3 + op[3], [mu(r, v) for v in b])], l))
            if op[0] == 'eq':
                F.append(([], l ^ r))
            if op[0] in ('S', 'p1'):
                th = d1(Y[op[3]], b)
                F += [([(3 + op[3], b)], th), ([(3 + op[4], [mu(th, v) for v in b])], mu(l, r))]
    O, s = batch(F, R(), len(M), k)
    O = [[v] for r in O for v in r]
    G = [[v] for r in M for v in r]
    u = []
    while len(G) > 1:
        r = R()
        o = sc(O, s, G, r, lie)
        if not o:
            return None
        O, s, G = o
        u.append(r)
    v = G[0][0]
    if lie:
        v = mu(s, inv(O[0][0]))
    if mu(O[0][0], v) != s:
        return None
    return dict(M=M, W=W2, u=u, v=v)


decide = (
    lambda c: c is not None and c['W'] == enc(c['M'], n) and d1([v for r in c['M'] for v in r], eqv(c['u'])) == c['v']
)
row = lambda p: toB(p, k)


def norm(S, a, c):
    P, P2 = [1], []
    lam = [c, a]
    for e in S:
        u = AS[mu(a, e) ^ c]
        s = E[(Lg[inv(a)] * (Q // 2)) % (Q - 1)]
        A, A2 = [mu(u, s)], [s]
        P, P2 = pa(pm(P, A), pm(lam, pm(P2, A2))), pa(pm(P, A2), pm(P2, A), pm(P2, A2))
    return toB(P, k // 2) + toB(P2, k // 2)


base = lambda S: step([], [row(fS(S))], [], [('base', S, 0)], 4)
random.seed(5)
ok = True
for it in range(30):
    S1 = [random.choice([R(), random.randrange(n)]) for _ in range(3)]
    S2 = [R() for _ in range(4)]
    b1, b2 = base(S1), base(S2)
    u = step([b1, b2], [row(fS(S1 + S2))], [], [('U', 3, 7, 0)], 6)
    d = step([u, b1], [row(fS(S2))], [], [('D', 3, 7, 0)], 6, tri=[(3, S1[0], 0)])
    a = R() | 1
    A = [[e for e in S1 + S2 if tr(mu(a, e)) == b] for b in (0, 1)]
    p = step(
        [u],
        [row(fS(A[0])), row(fS(A[1])), norm(A[0], a, 0), norm(A[1], a, c1)],
        [2, 3],
        [('p1', 3, None, 0, 1, 2, 3)],
        6,
        a=a,
    )
    q = step([p, d], [row(fS(S1 + S2))], [], [('U', 3, 4, 0)], 6)
    ok &= all(map(decide, (b1, b2, u, d, p, q)))
print('completeness (char 2, additive basis, halved hints, unequal child shapes, roots in domain):', ok)
S1 = [1000, 2000, 3000]
S2 = [4000]
b1, b2 = base(S1), base(S2)
# no final decider
f = [
    step([b1, b2], [row(fS([7]))], [], [('U', 3, 7, 0)], 8, lie=True, tri=[(3, 555, pe(fS([9, 9]), 555))])
    for _ in range(50)
]
print(
    'false union+false export triple: step verifier accepts',
    sum(x is not None for x in f),
    '/50; decider accepts',
    sum(map(decide, f)),
)
# partition of L*R with l=r
a = next(a for a in range(1, Q) if all(tr(mu(a, e)) == 1 for e in S1))
p = step(
    [b1, b1],
    [row(fS(S1 + S1)), row([1]), toB(fS(S1), 4) + [0] * 4, [1] + [0] * 7],
    [2, 3],
    [('p1', 3, 7, 0, 1, 2, 3)],
    20,
    a=a,
)
print('one-hint partition of LR, l=r, side 1 empty though all members are side 1: accepted', decide(p))
# fresh row as Evaluate output
c = step([], [[0] * k], [], [('evO', 0, 5, 0)], 20)
c2 = step([c, c], [row(fS([42]))], [], [('D', 3, 7, 0)], 20)
print('zero row via Evaluate, then Difference outputs anything:', decide(c), decide(c2))
# literal one-row canonical tree as child
lit = dict(M=[row(fS(S1))], W=enc([row(fS(S1))], n), u=None, v=None)
e = step([b2, lit], [row(fS(S1 + S2))], [], [('U', 3, 4, 0)], 10)
print('literal child union', decide(e))
e = [decide(step([b2, lit], [row(fS([1, 2, 3, 4000]))], [], [('U', 3, 4, 0)], 3)) for _ in range(200)]
print('literal child, false union accepted', sum(e))
# best cheats, per-point pass rate vs alpha
al = 1.05 * (k / n) ** 0.5
import copy


def rate(f, N=400):
    return sum(f() for _ in range(N)) / N


SL = list(range(0, 7))
SR = list(range(7, 14))
bl, br = base(SL), base(SR)
for t in (1, 2):
    print(
        'O=0 vs LR with 14 roots in D, t',
        t,
        rate(lambda: decide(step([bl, br], [[0] * k], [], [('U', 3, 7, 0)], t))),
        'pred',
        (14 / n) ** t,
        'alpha^t',
        al**t,
    )
mix = copy.deepcopy(b1)
fk = enc([row(fS([5000, 6000]))], n)[0]
mix['W'][3] = [fk[x] if x % 2 else mix['W'][3][x] for x in range(n)]
V = lambda c: decide(c)
for t in (1, 2):
    print(
        'mixed word: fake split',
        rate(lambda: V(step([mix], [row(fS([5000])), row(fS([6000]))], [], [('S', 3, None, 0, 1)], t))),
        'true split',
        rate(lambda: V(step([mix], [row(fS(S1[:1])), row(fS(S1[1:]))], [], [('S', 3, None, 0, 1)], t))),
    )
# a half-and-half one-row digest, certified as one set and consumed as the other, without and with its pin
fa, fb = fS(S1), fS([5000, 6000])
hw = [mix['W'][3]]


def certify(pin):
    z = R()
    tri = lambda i: [(i, z, pe(fa, z))] if pin else []
    da, db = (dict(M=[row(f)], W=hw, u=None, v=None) for f in (fa, fb))
    return V(step([b1, da], [], [], [('eq', 3, 4)], 1, tri=tri(4))) and V(
        step([db], [row(fb)], [], [('U', 0, None, 0)], 1, tri=tri(0), lie=pin)
    )


print(
    'digest certified as one set, consumed as another, t 1: no pin',
    sum(certify(False) for _ in range(600)),
    '/600; pin',
    sum(certify(True) for _ in range(600)),
    '/600',
)
