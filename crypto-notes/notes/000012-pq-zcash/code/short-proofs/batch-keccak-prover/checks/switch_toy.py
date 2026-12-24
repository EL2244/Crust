# bottom switch toy: K=GF(2^4) words, F=GF(2^8) claim field, E=GF(2^12) PCS field, C=GF(2^24); exhaustive over coins
import random

P = (1 << 24) | 0x87


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
        if a >> 24:
            a ^= P
    return r


def fr(a, n):
    for _ in range(n % 24):
        a = mul(a, a)
    return a


def pw(a, e):
    r = 1
    while e:
        if e & 1:
            r = mul(r, a)
        a = mul(a, a)
        e >>= 1
    return r


def sub(m):
    g = pw(2, (2**24 - 1) // (2**m - 1))
    o = [0, 1]
    while len(o) < 2**m:
        o.append(mul(o[-1], g))
    assert len(set(o)) == 2**m
    return o


K, F, E = sub(4), sub(8), sub(12)
Xg = K[2]
Y = F[2]
be = [pw(Xg, i) for i in range(4)]
Tr = lambda a: a ^ fr(a, 12)


def X(l):
    r = 0
    for a in l:
        r ^= a
    return r


yj = lambda s: [X(mul(fr(be[i], 24 - j), s[i]) for i in range(4)) for j in range(4)]
random.seed(1)
t = F[7]
assert t not in K
T = [pw(t, i) for i in range(4)]
bits = [[random.getrandbits(1) for _ in range(4)] for _ in range(16)]
wt = [random.choice(F) for _ in range(16)]
s = [X(wt[x] for x in range(16) if bits[x][i]) for i in range(4)]
word = [X(be[i] for i in range(4) if b[i]) for b in bits]
ok = 0
for _ in range(50):
    sg = [random.choice(E) ^ mul(Y, random.choice(E)) for _ in range(2)]
    A = [Tr(X(fr(mul(sg[j >> 1], w), j) for j in range(4))) for w in wt]
    ok += all(a in set(E) for a in A[:2]) and X(map(mul, A, word)) == Tr(
        X(fr(mul(sg[j >> 1], y), j) for j, y in enumerate(yj(s)))
    )
print('identity', ok, '/50')
err = lambda d, a, b: Tr(X(fr(mul((a, b)[j >> 1], y), j) for j, y in enumerate(d)))
w1 = 0
for D in F[1:]:
    ds = next([a, b, 0, 0] for a in K for b in K if a ^ mul(b, t) == D)
    d = yj(ds)
    w1 += all(err(d, random.choice(E), random.choice(E)) == 0 for _ in range(5))
print('coins in E, traced: false claims that pass for every coin', w1, '/255')
mx = 0
for _ in range(40):
    ds = [random.choice(K if _ % 2 else F) for i in range(4)]
    if not any(ds):
        continue
    d = yj(ds)
    best = 4096
    for pos in range(4):
        c = [random.choice(E) for _ in range(4)]
        z = 0
        for a in E:
            c[pos] = a
            z += err(d, c[0] ^ mul(Y, c[1]), c[2] ^ mul(Y, c[3])) == 0
        vals = set()
        for a in E[:3]:
            c[pos] = a
            vals.add(err(d, c[0] ^ mul(Y, c[1]), c[2] ^ mul(Y, c[3])))
        if len(vals) > 1:
            mx = max(mx, z)
            best = 0
    assert best == 0
print('coins in C, traced: always a non-constant coordinate, max roots', mx, 'of 4096 (bound 2)')
print('first equation under the trace: d killed for', sum(Tr(d) == 0 for d in F[1:]), '/255 (=|K|-1)')
# all in F, one coin for 4 conjugates: 8 roots attained with the first equation satisfied
best = 0
D = F[9]
for c in F:
    for _ in range(5):
        r = [0, c, random.choice(F), random.choice(F)]
        r[0] = D ^ X(mul(r[i], T[i]) for i in (1, 2, 3))
        d = yj(r)
        best = max(best, sum(X(fr(mul(a, y), j) for j, y in enumerate(d)) == 0 for a in F))
print('all in F, one coin for 4 conjugates: max roots seen', best, '(bound 8) of 256')
