# The six-round merge proof (Section 4) and its six checks on GF(2^4) < GF(2^8) (seeds of round 1 in GF(2^8), theta
# outside GF(2^4)): completeness, a dead slot, a prover that adjusts its messages to pass every check.
import random, itertools

random.seed(2)
EX = [0] * 510
LG = [0] * 256
x = 1
for i in range(255):
    EX[i] = EX[i + 255] = x
    LG[x] = i
    x = (x << 1) ^ x
    if x & 256:
        x ^= 0x11B
mul = lambda a, b: EX[LG[a] + LG[b]] if a and b else 0
inv = lambda a: EX[255 - LG[a]]


def pw(a, n):
    return 1 if n == 0 else (EX[LG[a] * n % 255] if a else 0)


B = [0] + [EX[17 * i] for i in range(15)]
be = [EX[17 * i] for i in range(4)]
be8 = be + [mul(EX[1], b) for b in be]
tr = lambda a: a ^ pw(a, 2) ^ pw(a, 4) ^ pw(a, 8)
bs = [next(y for y in B if all(tr(mul(y, be[j])) == (i == j) for j in range(4))) for i in range(4)]


def X(*a):
    r = 0
    for v in a:
        r ^= v
    return r


def pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] ^= mul(u, v)
    return r


def pa(a, b):
    return [u ^ v for u, v in itertools.zip_longest(a, b, fillvalue=0)]


def pe(a, z):
    r = 0
    for c in reversed(a):
        r = mul(r, z) ^ c
    return r


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


TH = [t for t in range(256) if t not in B]
br = {}
for t in TH:
    for m in range(256):
        br[t, pe([(m >> i) & 1 for i in range(8)], t)] = [(m >> i) & 1 for i in range(8)]

k, rb, cb, mb, db = 3, 1, 2, 3, 3
P1 = [0, 1]
P2 = [0, 1, 2]
R = random.randrange
S = lambda v: [1, mul(v[0], v[1]), mul(mul(v[0], v[1]), v[2]) ^ v[2]]
ip = lambda a, b: X(*[mul(u, w) for u, w in zip(a, b)])


def lag(D, p, z):
    r = 1
    for o in D:
        if o != p:
            r = mul(r, mul(z ^ o, inv(p ^ o)))
    return r


def interp(fn, d):  # coefficients of a polynomial of degree <= d
    D = list(range(d + 1))
    r = [0]
    for p in D:
        L = [fn(p)]
        for o in D:
            if o != p:
                L = pm(L, [mul(o, inv(p ^ o)), inv(p ^ o)])
        r = pa(r, L)
    return r


cells = [(a, b) for a in P1 for b in P2]
# layout: 12 bit rows a slot; cells (a,0),(a,1) hold rows 2a, 2a+1; (0,2) is wide on rows 4..11; (1,2) repeats row 4
lay = {(a, b): {2 * a + b: 1} for a in P1 for b in (0, 1)}
lay[0, 2] = {4 + j: be8[j] for j in range(8)}
lay[1, 2] = {4: 1}
strata = [B[4 * i : 4 * i + 4] for i in range(4)]
Th = max(k + 3 * rb, k + rb + 7) - 1


def roots(d, cond):  # a nonzero polynomial of degree d with d roots in K and cond != 0
    while 1:
        p = [1]
        for z in random.sample(range(256), d):
            p = pm(p, [z, 1])
        if cond(p):
            return p


def run(false0, false1, cheat):
    ph = [[[R(2) for _ in range(k)] for j in range(12)] for c in range(cb)]
    y = [R(256)]
    row = lambda c, p: [X(*[mul(w, ph[c][j][a]) for j, w in lay[p].items()]) for a in range(k)]
    E = []
    for c in range(cb):
        Ec = []
        for e in range(3):
            G = {p: [R(256) for _ in range(mb)] for p in cells}
            U = {p: [R(256) for _ in range(k)] for p in cells}
            U0 = [R(256)]
            G[0, 0][0] ^= X(*[ip(G[p], S(row(c, p))) ^ ip(U[p], row(c, p)) for p in cells]) ^ ip(U0, y)
            if e == 0 and (false0, false1)[c] == 1:
                G[0, 0][0] ^= 1 + R(255)
            Ec.append((G, U, U0))
        E.append(Ec)
    f = [[X(*[mul(be[j], ph[i // 3][4 * (i % 3) + j][a]) for j in range(4)]) for a in range(k)] for i in range(6)]
    s1 = [[R(256) for _ in range(2)] for j in range(rb + 1)]
    s2 = [[R(256) for _ in range(3)] for j in range(rb + 1)]
    psi = [[mul(s1[j][i // 3], s2[j][i % 3]) for j in range(rb + 1)] for i in range(6)]
    g = [0]
    for i in range(6):
        g = pa(g, pm(psi[i], f[i]))
    a = [R(256), R(256)]
    a2 = [R(256), R(256)]
    t = [R(256) for _ in range(3)]
    lam = [t[0], mul(t[0], t[1]), mul(mul(t[0], t[1]), t[2])]
    # word entry (p1, b) packs row (p1, b)
    Up = {0: [mul(a2[0], be8[j]) for j in range(k)], 1: [mul(a2[1], be8[j]) for j in range(k)], 2: [0] * k}

    def at(c, z1, z2):
        L = {p: mul(lag(P1, p[0], z1), lag(P2, p[1], z2)) for p in cells}
        fo = lambda F, n: [X(*[mul(L[p], F(p)[j]) for p in cells]) for j in range(n)]
        cm = lambda w: (
            lambda p: [X(*[mul(lam[e], E[c][e][w][p][j]) for e in range(3)]) for j in range(len(E[c][0][w][p]))]
        )
        return fo(lambda p: row(c, p), k), fo(cm(0), mb), fo(cm(1), k), fo(lambda p: Up[p[1]], k), L

    def Phi(c, z1, z2):
        r, G, U, V, _ = at(c, z1, z2)
        return ip(G, S(r)) ^ ip(U, r), ip(V, r)

    d1, d2 = (db + 1) * (len(P1) - 1), (db + 1) * (len(P2) - 1)
    sm = lambda p, D: X(*[pe(p, z) for z in D])
    ok = True

    def adjust(p, d, D, want):
        e = sm(p, D) ^ want
        if e and cheat:
            q = roots(d, lambda q: sm(q, D))
            p = pa(p, pm(q, [mul(e, inv(sm(q, D)))]))
        return p

    A = [interp(lambda z: X(*[Phi(c, z, b)[0] for b in P2]), d1) for c in range(cb)]
    Q = [interp(lambda z: X(*[Phi(c, z, b)[1] for b in P2]), len(P1) - 1) for c in range(cb)]
    om = [X(*[mul(mul(a[p], a2[b]), ip(be8, row(c, (p, b)))) for p in P1 for b in (0, 1)]) for c in range(cb)]
    if false0 == 2:
        e = 1 + R(255)
        om[0] ^= e
        w = lambda q: X(*[mul(a[p], pe(q, p)) for p in P1])
        if any(a):
            q = roots(1, w)
            Q[0] = pa(Q[0], pm(q, [mul(e, inv(w(q)))]))
    rhs = [ip([X(*[mul(lam[e], E[c][e][2][0]) for e in range(3)])], y) for c in range(cb)]
    A = [adjust(A[c], d1, P1, rhs[c]) for c in range(cb)]
    x1, x3 = R(256), R(256)
    cmb = lambda u: u[0] ^ mul(x3, u[1])
    Bq = [
        adjust(interp(lambda z: cmb(Phi(c, x1, z)), d2), d2, P2, pe(A[c], x1) ^ mul(x3, pe(Q[c], x1)))
        for c in range(cb)
    ]
    x2 = R(256)
    T = [at(c, x1, x2) for c in range(cb)]
    v = [list(T[c][0]) for c in range(cb)]
    Gh = [T[c][1][::-1] for c in range(cb)]
    J = [pm(Gh[c], S(v[c])) for c in range(cb)]
    UU = [[u ^ mul(x3, w) for u, w in zip(T[c][2], T[c][3])] for c in range(cb)]
    for c in range(cb):
        e = J[c][mb - 1] ^ ip(UU[c], v[c]) ^ pe(Bq[c], x2)
        if e and cheat == 1 or e and cheat and c:
            q = roots(2 * mb - 2, lambda q: q[mb - 1])
            J[c] = pa(J[c], pm(q, [mul(e, inv(q[mb - 1]))]))
        elif e and cheat:
            for _ in range(3000):
                w = pa(T[c][0], pm([1 + R(255)], pm([random.choice(TH), 1], [random.choice(TH), 1])))
                if ip(T[c][1], S(w)) ^ ip(UU[c], w) == pe(Bq[c], x2):
                    v[c] = w
                    J[c] = pm(Gh[c], S(w))
                    break
    x4, x5, th = R(256), R(256), random.choice(TH)
    ga = lambda c, j: mul(pw(x5, c), X(*[mul(T[c][4][p], lay[p].get(j, 0)) for p in cells]))
    ps = [
        [X(*[mul(bs[j], br[th, ga(i // 3, 4 * (i % 3) + j)][a]) for j in range(4)]) for a in range(8)] for i in range(6)
    ]
    gh = [0]
    for i in range(6):
        gh = pa(gh, pm(ps[i], f[i]))
    trr = lambda p: pe([tr(c) for c in p], th)
    want = X(*[mul(pw(x5, c), pe(v[c], th)) for c in range(cb)])
    # pass the trace check and as many points as a search finds, spread over strata
    if cheat and trr(gh) != want:
        for n in (8, 7, 6):
            for _ in range(400):
                Z = [1]
                for z in [z for s in strata for z in random.sample(s, 2)][:n]:
                    Z = pm(Z, [z, 1])
                w = pa(gh, pm(Z, [random.choice(B) for _ in range(k + 7 - n)]))
                if trr(w) == want:
                    break
            else:
                continue
            gh2 = w
            break
        else:
            gh2 = gh
    else:
        gh2 = gh
    assert len(trim(g)) <= k + rb and len(trim(gh2)) <= k + 7 and all(c in B for c in gh2)
    nv = [pe(Gh[c], x4) for c in range(cb)]
    # dead slot: any native value
    if false1:
        s = pe(S(v[1]), x4)
        nv[1] = mul(pe(J[1], x4), inv(s)) if s else 0
    for c in range(cb):
        ok &= (
            sm(A[c], P1) == rhs[c]
            and X(*[mul(a[p], pe(Q[c], p)) for p in P1]) == om[c]
            and sm(Bq[c], P2) == pe(A[c], x1) ^ mul(x3, pe(Q[c], x1))
        )
        ok &= J[c][mb - 1] ^ ip(UU[c], v[c]) == pe(Bq[c], x2) and pe(J[c], x4) == mul(nv[c], pe(S(v[c]), x4))
    ok &= trr(gh2) == want
    for s in strata:
        z = random.choice(s)
        col = [pe(u, z) for u in f]
        ok &= pe(g, z) == ip([pe(u, z) for u in psi], col) and pe(gh2, z) == ip([pe(u, z) for u in ps], col)
    return ok


bound = 3 / 256 + 4 / 256 + 8 / 256 + max(2 * mb - 2, k + 4 * rb + cb - 2) / 240 + (Th / 4) ** 4 / 256
print('sum of errors 2..6: %.3f' % bound)
for lab, a, n in (
    ('honest', (0, 0, 0), 300),
    ('false equation, honest messages', (1, 0, 0), 300),
    ('false dead slot 2, adjusted, slot 1 true', (0, 1, 1), 300),
    ('false equation, adjusted to J', (1, 0, 1), 1500),
    ('false evaluation, adjusted to J', (2, 0, 1), 1500),
    ('false equation, adjusted to the points', (1, 0, 2), 600),
    ('same beside a false dead slot', (1, 1, 2), 600),
):
    print(lab, 'accepted %.3f' % (sum(run(*a) for _ in range(n)) / n), flush=True)
