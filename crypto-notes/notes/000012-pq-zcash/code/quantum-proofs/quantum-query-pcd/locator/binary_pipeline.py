# Whole locator in the binary model, m = 6, a = 4, aJ = 2, n = 2 outputs: queries, U(c), greedy B, psi.
# usage: D walks; D >= 16 is the claim, smaller D a control
import sys, random, itertools, numpy as np
from greedy_set import Big, mons, add, red, pc
from binary_offsets import FIELDS, mul

m, a, aJ, D, T0 = 6, 4, 2, int(sys.argv[1]), 7
trials = int(sys.argv[2])
N = 64
big = Big(m, a, T0)
A = mons(m, a)
AJ = [i for i, s in enumerate(A) if pc(s) <= aJ]
mJ = sum(1 << i for i in AJ)


def exps(k, b):
    if k == 0:
        return [()]
    return [(i,) + t for i in range(b + 1) for t in exps(k - 1, b - i)]


EX = np.array([e for e in exps(m, D - a) if max(e) > 1])
ew = [sum(1 << i for i, s in enumerate(A) if (w & s) == s) for w in range(N)]
TAB = {
    P: np.array([[mul(x, y, P) for y in range(1 << (P.bit_length() - 1))] for x in range(1 << (P.bit_length() - 1))])
    for P in FIELDS.values()
}
par = np.array([pc(x) & 1 for x in range(16)])
cache = {}


def data(z):
    if z not in cache:
        P, x = z
        t = TAB[P]
        k = P.bit_length() - 1
        v = np.ones(len(EX), dtype=np.int64)
        for i, c in enumerate(x):
            pw = [1]
            for _ in range(D):
                pw.append(int(t[pw[-1], c]))
            v = t[v, np.array([1, c] + [pw[j] ^ pw[j - 1] for j in range(2, D + 1)])[EX[:, i]]]

        def pr(f):
            o = 1
            for y in f:
                o = int(t[o, y])
            return o

        mv = [pr(x[i] for i in range(m) if s >> i & 1) for s in A]
        cache[z] = (
            v.astype(np.int8),
            [sum(((y >> j) & 1) << i for i, y in enumerate(mv)) for j in range(k)],
            [pr(x[i] ^ (0 if w >> i & 1 else 1) for i in range(m)) for w in range(N)],
        )
        if len(cache) > 300:
            cache.pop(next(iter(cache)))
    return cache[z]


def U(phi):
    b = []
    for j in range(2):
        code = np.zeros(len(EX), dtype=np.int64)
        Q = []
        for z, lam in phi:
            v, qz, _ = data(z)
            for i, col in enumerate(qz):
                code |= par[TAB[z[0]][1 << i, v] & lam[j]] << len(Q)
                Q.append(col)
        for c in np.unique(code):
            u = 0
            for i, col in enumerate(Q):
                if int(c) >> i & 1:
                    u ^= col
            b = add(b, u)
    return b


def lift(u):
    f = [0] * N
    for i, s in enumerate(A):
        f[s] = u >> i & 1
    for i in range(m):
        for s in range(N):
            if not s >> i & 1:
                f[s] ^= f[s | 1 << i]
    return sum(x << w for w, x in enumerate(f))


assert all(min(pc(lift(ew[w]) ^ (1 << w) ^ c) for c in big.code) == 0 for w in range(N))


def psi(phi, b, w, r):
    rows = [[u, 0] for u in b] + [[red(b, ew[w]), 1]]
    rows.sort()
    q = r.getrandbits(len(A))
    for u, y in rows:
        if pc(q & u) & 1 != y:
            q ^= 1 << (u.bit_length() - 1)
    assert pc(q & ew[w]) & 1 and not any(pc(q & u) & 1 for u in b)
    o = [0, 0]
    for z, lam in phi:
        _, qz, eq = data(z)
        y = int(TAB[z[0]][sum((pc(q & c) & 1) << i for i, c in enumerate(qz)), eq[w]])
        for j in range(2):
            o[j] ^= pc(y & lam[j]) & 1
    return o


B = lambda b: big.loc([lift(u) for u in b])[1]


def plus(b, zs):
    for z in zs:
        for c in data(z)[1]:
            b = add(b, c)
    return b


r = random.Random(8)
st = dict(steps=0, coset=0, sub=0, load_per_wt=0, unload_per_wt=0, size=0, wd=0, L1n=0, L1bad=0, L2n=0, L2bad=0, RJ=0)


def pt(base):
    P = FIELDS[r.choice(['gf4', 'gf4', 'gf8'])]
    x = list(base)
    for i in r.sample(range(m), r.choice([0, 1])):
        x[i] ^= 1
    t = r.randrange(2, 1 << (P.bit_length() - 1))
    for i in r.sample(range(3), r.choice([1, 1, 2, 3])):
        x[i] = r.choice([t, t ^ 1, r.randrange(1 << (P.bit_length() - 1))])
    return P, tuple(x)


wt = lambda z: z[0].bit_length() - 1
lm = lambda z: [r.randrange(1 << wt(z)) for _ in range(2)]
for trial in range(trials):
    base = [r.randrange(2) for _ in range(m)]
    J = [pt(base)]
    pts = []
    while 1:
        z = pt(base)
        if sum(map(wt, J + pts + [z])) > T0:
            break
        pts.append(z)
    if r.random() < 0.5:
        pts = pts + J
    bJ = []
    for c in data(J[0])[1]:
        bJ = add(bJ, c & mJ)
    RJ = {w for w in range(N) if not red(bJ, ew[w] & mJ)}
    st['RJ'] += len(RJ) > wt(J[0])
    phi = []
    b = []
    B1 = set()
    for _ in range(5):
        z = r.choice(pts)
        held = [l for y, l in phi if y == z]
        l = lm(z)
        if held and r.random() < 0.4:
            l = held[0]
        nl = [x ^ y for x, y in zip(l, held[0])] if held else l
        p2 = [(y, k) for y, k in phi if y != z] + [(z, nl)]
        b2 = U(p2)
        B2 = B(b2)
        bp = plus(b, [z])
        bp2 = plus(b2, [z])
        Bp = B(bp)
        st['steps'] += 1
        st['coset'] += len(bp) != len(bp2) or any(red(bp, u) for u in bp2)
        st['sub'] += not (B1 <= Bp and B2 <= Bp)
        st['load_per_wt'] = max(st['load_per_wt'], len(Bp - B1) / wt(z))
        st['unload_per_wt'] = max(st['unload_per_wt'], len(Bp - B2) / wt(z))
        st['size'] += len(B2) > len(b2)
        p3 = p2 + [(J[0], lm(J[0]))]
        b3 = U(p3)
        B3 = B(b3)
        for w in range(N):
            if w in B2:
                continue
            y = psi(p2, b2, w, r)
            st['wd'] += y != psi(p2, b2, w, r)
            if w not in Bp:
                st['L1n'] += 1
                st['L1bad'] += y != psi(phi, b, w, r)
            if w not in B3 | RJ:
                st['L2n'] += 1
                st['L2bad'] += y != psi(p3, b3, w, r)
        phi, b, B1 = p2, b2, B2
print('pipe m 6 a 4 aJ 2 D', D, 'need 16', st)
