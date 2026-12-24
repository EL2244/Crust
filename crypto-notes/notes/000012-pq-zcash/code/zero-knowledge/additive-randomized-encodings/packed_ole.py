# packed OLE over GF(2^128), exact chi-square values in small groups, exact full-view distance at q=5
import itertools, math
from collections import Counter
from fractions import Fraction as Fr
from gf256 import rnd, R, mul, inv, pmul, padd, pmod, ev, st, interp


def irr16(Z):  # degree 16: x^(q^16)=x and gcd(x^(q^8)-x,Z)=1
    h = [0, 1] + [0] * 14
    hs = []
    for i in range(16):
        for _ in range(8):
            h = pmod(pmul(h, h), Z)
        hs.append(h)
    if hs[15] != [0, 1] + [0] * 14:
        return False
    a, b = Z[:], padd(hs[7], [0, 1])
    while any(b):
        while not b[-1]:
            b.pop()
        c = inv(b[-1])
        b = [mul(c, u) for u in b]
        a, b = b, (pmod(a, b) if len(b) > 1 else [0])
    return len(a) == 1


while True:
    Z = R(16) + [1]
    if irr16(Z):
        break


def igp(Z, a, b, N, t, s, T, alpha=256):
    m = len(Z) - 1
    D = a + b
    assert N == 2 * m + t + s - 1
    xs = list(range(N))
    ok = 0
    mc = 0
    for _ in range(T):
        X, G, be = R(m), R(m), R(m)
        Xp = padd(X, pmul(Z, R(N - m)))
        Gp = padd(G, pmul(Z, R(t)))
        bp = padd(be, pmul(Z, R(s)))
        z = []
        k = 0
        for x in xs:
            A = [rnd.randrange(alpha) for _ in range(a)]
            B = [rnd.randrange(alpha) for _ in range(b - 1)]
            u = ev(bp, x)
            for e in B:
                u ^= e
            B.append(u)
            g1, U1 = st(A, D)
            g2, U2 = st(B, D)
            gj = ev(Gp, x)
            U1[D - 1] ^= gj
            U1[D] ^= ev(Xp, x) ^ mul(g1[1], gj)
            o = 0
            for p_, v, w in zip(reversed(pmul(g1, g2, D + 1)), U1, U2):
                o ^= mul(p_, v ^ w)
            z.append(o)
            k += len(set(A + B)) < D
        mc = max(mc, k)
        ok += pmod(interp(xs, z), Z) == pmod(padd(X, pmul(be, G)), Z)
    print(
        'packed irreducible Z deg',
        m,
        'a,b',
        a,
        b,
        'N',
        N,
        'alphabet',
        alpha,
        'correct',
        ok,
        '/',
        T,
        'max collisions',
        mc,
        'bytes',
        N * (2 * D + 1),
    )


igp(Z, 3, 3, 181, 48, 102, 100)
igp(Z, 3, 3, 181, 48, 102, 30, 2)
igp(Z, 2, 3, 60, 10, 19, 50, 3)


# exact chi2 in groups: A free, and both sums prescribed; group = Z_n or F_2^r
def chi(n, op, a, b, both):
    law = lambda k: [(c, __import__('functools').reduce(op, c)) for c in itertools.product(range(n), repeat=k)]
    LA, LB = Counter(), Counter()
    for c, s in law(a):
        LA[tuple(sorted(c)), s] += 1
    for c, s in law(b):
        LB[tuple(sorted(c)), s] += 1
    Un = Counter()
    L = {}
    for (A, s), x in LA.items():
        for (B, u), y in LB.items():
            k = tuple(sorted(A + B))
            Un[k] += x * y
            L.setdefault((s, u) if both else u, Counter())[k] += x * y
    out = {}
    for key, l in L.items():
        tot = sum(l.values())
        c = sum(Fr(v * v, Un[k]) for k, v in l.items()) * n ** (a + b - both) / tot**2 - 1
        out.setdefault((key[0] == key[1]) if both else 0, set()).add(c * math.comb(a + b, a))
    return {k: [str(x) for x in sorted(v)] for k, v in out.items()}


for n, nm, op in (
    (4, 'xor', lambda x, y: x ^ y),
    (8, 'xor', lambda x, y: x ^ y),
    (2, 'Z', lambda x, y: (x + y) % 2),
    (3, 'Z', lambda x, y: (x + y) % 3),
    (4, 'Z', lambda x, y: (x + y) % 4),
    (6, 'Z', lambda x, y: (x + y) % 6),
):
    print(
        nm,
        n,
        'M*chi2',
        [((a, b), chi(n, op, a, b, 0)[0], chi(n, op, a, b, 1)) for a, b in ((1, 1), (2, 2), (3, 3), (1, 2), (4, 2))],
    )
# full view, exact: q=5,m=1,t=1,s=1,N=3,a=b=1
q = 5
V = {}
for X, G, be in itertools.product(range(q), repeat=3):
    for A, r, u in itertools.product(range(q), repeat=3):
        B = -be % q
        k = (-(A + B) % q, A * B % q, (r + u) % q, (G + r * A + u * B) % q, (X + A * G + r * A * A + u * B * B) % q)
        V.setdefault(k, Counter())[X, G, be] += 1
cl = Counter(tuple(sorted(v.items())) for v in V.values())
P = {}
for i, (v, w) in enumerate(cl.items()):
    for k, c in v:
        P.setdefault(k, []).append((i, c * w))


def full(X, G, be, t):
    L = Counter()
    for T, r, W0, W1 in itertools.product(range(q) if t else [0], range(q), range(q), range(q)):
        ps = [P[(X + (x - 4) * (W0 + W1 * x)) % q, (G + (x - 4) * T) % q, (be + (x - 4) * r) % q] for x in range(3)]
        for (i, a), (j, b), (k, c) in itertools.product(*ps):
            L[i, j, k] += a * b * c
    s = sum(L.values())
    return {k: Fr(v, s) for k, v in L.items()}


sd = lambda a, b: sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b)) / 2
for t in (1, 0):
    print(
        't',
        t,
        'SD same out, same beta, other Gamma',
        sorted({str(sd(full(1, 0, be, t), full((1 - be * G) % q, G, be, t))) for be in (0, 2) for G in (1, 3)}),
        'Pr[Bin(3,1/5)>t]',
        Fr(13, 125) if t else Fr(61, 125),
    )
print('other output: SD', sd(full(1, 2, 3, 1), full(2, 2, 3, 1)))
