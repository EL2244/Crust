# Interactive toy of the protocol. B=GF(2^6)<K=GF(2^12)<F=GF(2^24), n=64.
import random, itertools
from array import array

N = 2**24 - 1
ex = array('I', bytes(4 * N))
lg = array('I', bytes(4 * (N + 1)))
a = 1
for i in range(N):
    ex[i] = a
    lg[a] = i
    a <<= 1
    if a >> 24:
        a ^= 0x1000087
assert a == 1 and all(ex[N // p] != 1 for p in (3, 5, 7, 13, 17, 241))
mul = lambda a, b: ex[(lg[a] + lg[b]) % N] if a and b else 0
inv = lambda a: ex[-lg[a] % N]
pw = lambda a, e: ex[lg[a] * e % N] if a else int(e == 0)
Fr = lambda a, m: pw(a, 2 ** (m % 24))


def X(it):
    s = 0
    for x in it:
        s ^= x
    return s


def prod(it):
    s = 1
    for x in it:
        s = mul(s, x)
    return s


dot = lambda u, v: X(mul(a, b) for a, b in zip(u, v))


def ev(p, x):
    s = 0
    for c in reversed(p):
        s = mul(s, x) ^ c
    return s


def pm(p, q):
    o = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            o[i + j] ^= mul(x, y)
    return o


sub = lambda d: [0] + [ex[N // (2**d - 1) * i] for i in range(2**d - 1)]
B = sub(6)
K = sub(12)
Ks = set(K)
R = random.Random(1)
rF = lambda: R.randrange(2**24)
eps = B[1:7]


def solve(M, v):  # square system over F
    n = len(M)
    M = [r[:] + [x] for r, x in zip(M, v)]
    for i in range(n):
        p = next(j for j in range(i, n) if M[j][i])
        M[i], M[p] = M[p], M[i]
        iv = inv(M[i][i])
        M[i] = [mul(iv, x) for x in M[i]]
        for j in range(n):
            if j != i and M[j][i]:
                c = M[j][i]
                M[j] = [x ^ mul(c, y) for x, y in zip(M[j], M[i])]
    return [r[n] for r in M]


def dual(bas, step):  # trace-dual basis
    d = len(bas)
    tr = lambda x: X(Fr(x, step * m) for m in range(d))
    G = [[tr(mul(a, b)) for b in bas] for a in bas]
    return [dot(solve(G, [int(i == j) for j in range(d)]), bas) for i in range(d)], tr


th, trB = dual(eps, 1)


def comps(z):
    du, tr = dual([pw(z, a) for a in range(c)], 6)
    return lambda v: [tr(mul(v, d)) for d in du]


w, mu, H, t, rho, c = 8, 6, 3, 2, 4, 4
k = mu * H
r = rho - 1
Kg = k + c * mu - 1
rowR = [2, 3, 2]
colR = [3, 2]
nodes = B[:5]
co0 = comps(2)


def lag(n, i, x):
    return prod(mul(x ^ nodes[j], inv(nodes[i] ^ nodes[j])) for j in range(n) if j != i)


def fold(V, Rr, x):
    L = [lag(Rr, i, x) for i in range(Rr)]
    return [[X(mul(L[i], V[q + i][d]) for i in range(Rr)) for d in range(len(V[0]))] for q in range(0, len(V), Rr)]


def vals(A, V, Rr):
    return [X(dot(x, y) for x, y in zip(fold(A, Rr, nodes[i]), fold(V, Rr, nodes[i]))) for i in range(1, 2 * Rr - 1)]


def kap(Rr, x):
    l0 = lag(2 * Rr - 1, 0, x)
    return l0, [lag(2 * Rr - 1, i, x) ^ (l0 if i < Rr else 0) for i in range(1, 2 * Rr - 1)]


J = list(range(t + 1, t + 8)) + [t]  # the last pad sits on the filler column


def chal():
    C = dict(
        y=[R.choice(K) for _ in range(rho)],
        a=[R.choice(K) for _ in range(rho)],
        row=[rF() for _ in rowR],
        b=rF() or 1,
        col=[rF() for _ in colR],
        x=[R.choice(B[:32]), R.choice(B[32:])],
    )
    while 1:
        C['z'] = rF()
        if C['z'] not in Ks:
            break
    C['co'] = comps(C['z'])
    return C


zp = lambda C, i: [mul(y, pw(a, i)) for y, a in zip(C['y'], C['a'])]


def br(p, co):
    o = [0] * (len(p) + (c - 1) * mu)
    for d, v in enumerate(p):
        for a, x in enumerate(co(v)):
            o[d + a * mu] ^= x
    return o


def tens(Rs, xs, n):
    V = [[int(i == j) for j in range(n)] for i in range(n)]
    for Rr, x in zip(Rs, xs):
        V = fold(V, Rr, x)
    return V[0]


rowsof = lambda f, p, m: f + [[co0(v)[a] for v in q] for q in (p, m) for a in range(c)]


def prove(C, A, f, p, m, u0):
    rows = rowsof(f, p, m)
    g = u0[:]
    for i, q in enumerate(rows):
        g = [x ^ y for x, y in zip(g, pm(zp(C, i), q))]
    Z = [[0] * k] * 4
    V = f + Z
    A = A + Z
    ms = []
    l = [0] * k
    jj = iter(J)
    for Rr, x in zip(rowR, C['row']):
        l0, ks = kap(Rr, x)
        l = [mul(l0, v) for v in l]
        for s, kk in zip(vals(A, V, Rr), ks):
            j = next(jj)
            ms.append(s ^ p[j])
            l[j] ^= kk
        A = fold(A, Rr, x)
        V = fold(V, Rr, x)
    a, fr, b = A[0], V[0], C['b']
    e = [dot(l, fr), dot(a, p) ^ dot(l, m), dot(a, m)]
    G = [x ^ mul(b, y) ^ mul(mul(b, b), z) for x, y, z in zip(fr, p, m)]
    om = [x ^ mul(inv(b), y) for x, y in zip(a, l)]
    Gs = [G[j::mu] for j in range(mu)]
    Os = [om[j::mu] for j in range(mu)]
    cs = []
    for Rr, x in zip(colR, C['col']):
        cs += vals(Os, Gs, Rr)
        Os = fold(Os, Rr, x)
        Gs = fold(Gs, Rr, x)
    u = tens(colR, C['col'], mu)
    return dict(g=g, ms=ms, e=e, cs=cs, h=Gs[0], g2=br(pm(u[::-1], G), C['co']))


def leaf(f, p, m, u0, x):
    return [ev(q, x) for q in rowsof(f, p, m)] + [ev(u0, x)]


def vstate(C, A, y, P):
    A = A + [[0] * k] * 4
    l = [0] * k
    jj = iter(J)
    mi = iter(P['ms'])
    for Rr, x in zip(rowR, C['row']):
        l0, ks = kap(Rr, x)
        l = [mul(l0, v) for v in l]
        y = mul(l0, y)
        for kk in ks:
            l[next(jj)] ^= kk
            y ^= mul(kk, next(mi))
        A = fold(A, Rr, x)
    b = C['b']
    e = P['e']
    y ^= mul(e[0], inv(b)) ^ mul(b, e[1]) ^ mul(mul(b, b), e[2])
    om = [x ^ mul(inv(b), v) for x, v in zip(A[0], l)]
    Os = [om[j::mu] for j in range(mu)]
    ci = iter(P['cs'])
    for Rr, x in zip(colR, C['col']):
        l0, ks = kap(Rr, x)
        y = mul(l0, y) ^ X(mul(kk, next(ci)) for kk in ks)
        Os = fold(Os, Rr, x)
    return Os[0], y


def clear(C, A, y, P):
    o, y = vstate(C, A, y, P)
    return (
        [len(P[s]) for s in ('g', 'h', 'g2')] == [k + r, H, Kg]
        and all(v in B for v in P['g2'])
        and dot(o, P['h']) == y
        and ev(P['g2'][mu - 1 :: mu], C['z']) == ev(P['h'], C['z'])
    )


def point(C, P, x, U):
    rr = tens(rowR, C['row'], 12)
    u = tens(colR, C['col'], mu)
    b = C['b']
    V = dot(rr, U[:w]) ^ mul(b, ev(U[w : w + c], 2)) ^ mul(mul(b, b), ev(U[w + c : w + 2 * c], 2))
    return ev(P['g'], x) == U[-1] ^ X(mul(ev(zp(C, i), x), U[i]) for i in range(w + 2 * c)), ev(P['g2'], x) == ev(
        C['co'](mul(V, ev(u[::-1], x))), pw(x, mu)
    )


coins = lambda: (
    [[R.choice(B) for _ in range(k)] for _ in range(w)],
    [rF() for _ in range(k)],
    [rF() for _ in range(k)],
    [R.choice(K) for _ in range(k + r)],
)
wts = lambda: [[0] * (t + 1) + [rF() for _ in range(k - t - 1)] for _ in range(w)]
ip = lambda A, f: X(dot(x, y) for x, y in zip(A, f))
# 1 completeness, 2 false claim, 3 bit descent, 4 exact leakage
ok = 0
fa = []
for _ in range(10):
    C = chal()
    A = wts()
    f, p, m, u0 = coins()
    P = prove(C, A, f, p, m, u0)
    y = ip(A, f)
    L = [leaf(f, p, m, u0, x) for x in B]
    ok += clear(C, A, y, P) and all(all(point(C, P, x, U)) for x, U in zip(B, L))
    # a false claim whose h has one coefficient more, to pass the check at z with the honest g2
    o, y2 = vstate(C, A, y ^ 1, P)
    d = mul(y2 ^ dot(o, P['h']), inv(o[0]))
    long = dict(P, h=[P['h'][0] ^ d] + P['h'][1:])
    long['h'].append(mul(ev(long['h'], C['z']) ^ ev(P['g2'][mu - 1 :: mu], C['z']), inv(pw(C['z'], H))))
    assert not clear(C, A, y ^ 1, long)
    # false claim: adjust h, then add Z*q to g2 with Z vanishing on Kg-c points
    o, y2 = vstate(C, A, y ^ 1, P)
    P['h'][0] ^= mul(y2 ^ dot(o, P['h']), inv(o[0]))
    Z = [1]
    for x in B[: Kg - c]:
        Z = pm(Z, [x, 1])
    lam = [ev(([0] * i + Z)[mu - 1 :: mu], C['z']) for i in range(c)]
    need = ev(P['h'], C['z']) ^ ev(P['g2'][mu - 1 :: mu], C['z'])
    try:
        q = solve([list(x) for x in zip(*[C['co'](v) for v in lam])], C['co'](need))
        P['g2'] = [x ^ v for x, v in zip(P['g2'], pm(Z, q))]
        assert clear(C, A, y ^ 1, P)
        fa.append(sum(all(point(C, P, x, U)) for x, U in zip(B, L)))
    except StopIteration:
        pass
print('complete', ok, 'of 10; false claim, points passing', fa, 'bound', Kg + r - 1, 'planted zeros', Kg - c)
# 3 bit descent L=6=2*3 : identities of the reduction
ok = 0
for _ in range(10):
    Wd = [R.choice(B) for _ in range(20)]
    phi = [[rF() for _ in range(6)] for _ in Wd]
    y = X(mul(phi[i][b], trB(mul(th[b], Wd[i]))) for i in range(20) for b in range(6))
    psi = {m: [X(mul(ph[b], Fr(th[b], m)) for b in range(6)) for ph in phi] for m in range(6)}
    d = 1
    good = True
    for Lt in (2, 3):
        I = [m for m in range(6) if m % (d * Lt) == 0]
        ys = [X(dot([Fr(v, -l * d) for v in psi[m + l * d]], [Fr(v, m) for v in Wd]) for m in I) for l in range(Lt)]
        good &= y == X(Fr(v, l * d) for l, v in enumerate(ys))
        be = rF()
        y = ev(ys, be)
        psi = {m: [X(mul(pw(be, l), Fr(psi[m + l * d][i], -l * d)) for l in range(Lt)) for i in range(20)] for m in I}
        d *= Lt
    ok += good and y == dot(psi[0], Wd)
print('descent identities', ok, 'of 10')


# 4 exact leakage: rank over GF(2) of (claim, view) modulo coins, minus rank of the claim
def red(bas, v):
    while v and v.bit_length() in bas:
        v ^= bas[v.bit_length()]
    if v:
        bas[v.bit_length()] = v


for _ in range(3):
    C = chal()
    A = wts()
    cols = {}
    ex3 = next(x for x in B if x not in C['x'])
    for nm, idx, bas in (
        ('f', list(itertools.product(range(w), range(k))), eps),
        ('p', range(k), [1 << i for i in range(24)]),
        ('m', range(k), [1 << i for i in range(24)]),
        ('u', range(k + r), K[1:13]),
    ):
        for i in idx:
            for v in bas:
                f = [[0] * k for _ in range(w)]
                p = [0] * k
                m = [0] * k
                u0 = [0] * (k + r)
                if nm == 'f':
                    f[i[0]][i[1]] = v
                else:
                    dict(p=p, m=m, u=u0)[nm][i] = v
                P = prove(C, A, f, p, m, u0)
                V = (
                    [ip(A, f)]
                    + sum((P[s] for s in ('g', 'ms', 'e', 'cs', 'h', 'g2')), [])
                    + sum((leaf(f, p, m, u0, x) for x in C['x'] + [ex3]), [])
                )
                cols[nm, i, v] = V

    def leak(drop, extra=False):
        pk = lambda V: X(x << 24 * i for i, x in enumerate(V if extra else V[: -(w + 2 * c + 1)]))
        bas = {}
        pb = {}
        for q, V in cols.items():
            if not (q[0] == 'f' and q[1][1] > t) and not drop(q):
                red(bas, pk(V))
        n0 = len(bas)
        for q, V in cols.items():
            if q[0] == 'f' and q[1][1] > t:
                red(bas, pk(V))
                red(pb, V[0])
        return len(bas) - n0 - len(pb)

    print(
        'leaked bits',
        leak(lambda q: 0),
        'controls: extra opening',
        leak(lambda q: 0, True),
        'no filler',
        leak(lambda q: q[0] == 'f' and q[1][1] == t),
        'p=0 off pads and tail',
        leak(lambda q: q[0] == 'p' and q[1] >= t and q[1] not in J),
        'no m',
        leak(lambda q: q[0] == 'm'),
        'no u0',
        leak(lambda q: q[0] == 'u'),
        'u0 of degree<k',
        leak(lambda q: q[0] == 'u' and q[1] >= k),
        flush=True,
    )
