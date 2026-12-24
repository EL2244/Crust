# toy digest over a random linear code (k=768, four strata): forgeries by linear algebra and the effect of three design
# rules; one stratum over an interleaved code
import hashlib, random, math, itertools
import numpy as np

R = random.Random(7)
k, b, l = 768, 32, 48
L = [(96, 4), (40, 4), (20, 4), (10, 4)]
t = [3, 2, 2, 2]  # t: points checked in each stratum
off = [k]
for N, ta in L:
    off.append(off[-1] + N * ta)
nv = off[-1]
par = lambda x: bin(x).count('1') & 1


def H(j, i, x, ta):
    return int.from_bytes(hashlib.sha256(b'%d,%d,%d' % (j, i, x)).digest()[:4], 'big') & ((1 << ta) - 1)


def mk(last):
    E = []
    for j, (N, ta) in enumerate(L):
        lo = (off[j - 1] if j else 0) if last else 0
        E.append([[R.getrandbits(off[j] - lo) << lo for _ in range(b)] for _ in range(N)])
    lo = off[-2] if last else 0
    D = [1 << (lo + z) for z in range(nv - lo)] if last else [R.getrandbits(nv) for _ in range(l)]
    return E, D


ap = lambda M, u: sum(par(r & u) << z for z, r in enumerate(M))
tag = lambda u, j, i: (u >> (off[j] + i * L[j][1])) & ((1 << L[j][1]) - 1)


def honest(E, S, upto=len(L)):
    u = S
    for j in range(upto):
        for i in range(L[j][0]):
            u |= H(j, i, ap(E[j][i], u), L[j][1]) << (off[j] + i * L[j][1])
    return u


def frac(E, u):
    return [sum(H(j, i, ap(E[j][i], u), ta) == tag(u, j, i) for i in range(N)) / N for j, (N, ta) in enumerate(L)]


def bits(f):
    return sum(tt * (-math.log2(x) if x > 0 else 99) for tt, x in zip(t, f))


def solve(eqs, fixm, fixv):
    piv = {}
    for r, c in eqs:
        c ^= par(r & fixv)
        r &= ~fixm
        while r:
            h = r.bit_length() - 1
            if h in piv:
                r ^= piv[h][0]
                c ^= piv[h][1]
            else:
                piv[h] = (r, c)
                break
        if not r and c:
            return None
    u = R.getrandbits(nv) & ~fixm
    for h in sorted(piv):
        r, c = piv[h]
        u &= ~(1 << h)
        if par(r & u) ^ c:
            u |= 1 << h
    return u | fixv


def attack(E, D, d, a, ma, m, pos=None):
    # a=-1: S free; else S is fixed at random, with true tags before stratum a and at ma points of a. m[j]: points fixed
    # true in a later stratum j
    fm = fv = 0
    if a >= 0:
        u = honest(E, R.getrandbits(k), a + 1)
        fm = (1 << (off[a] + ma * L[a][1])) - 1
        fv = u & fm
    eqs = [(r, (d >> z) & 1) for z, r in enumerate(D)]
    for j in range(a + 1, len(L)):
        for i in (pos[j] if pos else range(m[j])):
            x = R.getrandbits(b)
            ta = L[j][1]
            eqs += [(r, (x >> z) & 1) for z, r in enumerate(E[j][i])]
            fm |= ((1 << ta) - 1) << (off[j] + i * ta)
            fv |= H(j, i, x, ta) << (off[j] + i * ta)
    return solve(eqs, fm, fv)


def best(a):
    B = (1e9,)
    for ma in (range(1, L[a][0] + 1) if a >= 0 else [0]):
        for m in itertools.product(*[range(min(N, 40) + 1) if j > a else [0] for j, (N, ta) in enumerate(L)]):
            f = k if a < 0 else (L[a][0] - ma) * L[a][1]
            ok = True
            for j in range(a + 1, len(L)):
                f -= m[j] * b
                if f < 0:
                    ok = False
                    break
                f += (L[j][0] - m[j]) * L[j][1]
            if not ok or f < l:
                continue
            fr = [
                1 if j < a else (lambda x, p: x + (1 - x) * p)((ma if j == a else m[j]) / N, 2.0**-ta)
                for j, (N, ta) in enumerate(L)
            ]
            v = bits(fr)
            if v < B[0]:
                B = (v, ma, m, f - l, fr)
    return B


E, D = mk(False)
S = R.getrandbits(k)
u0 = honest(E, S)
d = ap(D, u0)
MS = (1 << k) - 1
print('honest', frac(E, u0))
for a in range(-1, len(L)):
    B = best(a)
    if len(B) == 1:
        print('start', a, 'infeasible by count')
        continue
    v, ma, m, sl, fr = B
    fs = []
    ok = 0
    over = 0
    for tr in range(8):
        u = attack(E, D, d, a, ma, m)
        if u is not None:
            assert ap(D, u) == d and u & MS != S
            ok += 1
            fs.append(frac(E, u))
        jj = max([j for j in range(a + 1, len(L)) if m[j] < L[j][0]], default=None)
        if jj is not None:
            m2 = list(m)
            m2[jj] += 1 + sl // (b + 4)
            over += attack(E, D, d, a, ma, m2) is not None
    av = [sum(x) / len(fs) for x in zip(*fs)] if fs else None
    print(
        'start',
        a,
        'ma',
        ma,
        'pins',
        m,
        'slack',
        sl,
        'pred bits %.2f' % v,
        'solved',
        ok,
        '/8 meas bits %.2f' % (bits(av) if av else -1),
        'one pin over budget solved',
        over,
        '/8',
    )
# inputs that see only the last stratum, then the same attack on inputs that see all strata
E1, D1 = mk(True)
u1 = honest(E1, S)
d1 = ap(D1, u1)
fs = []
for tr in range(8):
    eq = [(r, par(r & u1)) for i in range(k // b - 1) for r in E1[0][i]]
    u = solve(eq, ((1 << nv) - 1) & ~MS, u1 & ~MS)
    assert u & MS != S
    fs.append(frac(E1, u))
av = [sum(x) / 8 for x in zip(*fs)]
print('last stratum only', av, 'bits %.2f' % bits(av))
fs = []
for tr in range(8):
    eq = [(r, par(r & u0)) for i in range(k // b - 3) for r in E[0][i]] + [(r, par(r & u0)) for r in D]
    u = solve(eq, ((1 << nv) - 1) & ~MS, u0 & ~MS)
    fs.append(frac(E, u))
av = [sum(x) / 8 for x in zip(*fs)]
print('same attack, all strata', av, 'bits %.2f' % bits(av))
# two objects under one prover-made digest, half the points true for each; optional shared points in the later strata;
# S(z) is modelled by 32 parities of S drawn from the digest input
for sh in [(0, 0, 0, 0), (0, 6, 12, 10)]:
    fm = 0
    eq = [(r, 0) for r in D]
    for j in range(len(L)):
        for i in range(sh[j]):
            eq += [(r, 0) for r in E[j][i]]
            fm |= 15 << (off[j] + 4 * i)
    dl = solve(eq, fm, 0)
    u = R.getrandbits(k)
    for j, (N, ta) in enumerate(L):
        for i in range(N):
            y = H(j, i, ap(E[j][i], u), ta) if i & 1 else H(j, i, ap(E[j][i], u ^ dl), ta) ^ tag(dl, j, i)
            u |= y << (off[j] + i * ta)
    w = u ^ dl
    z = random.Random(ap(D, u))
    Pn = [z.getrandbits(k) for _ in range(32)]
    print(
        'two objects, shared',
        sh,
        'same d',
        ap(D, u) == ap(D, w),
        'S differ',
        u & MS != w & MS,
        'bits %.2f %.2f' % (bits(frac(E, u)), bits(frac(E, w))),
        'S(z) equal',
        ap(Pn, u) == ap(Pn, w),
    )
# tags fixed after the positions
ok = 0
for tr in range(8):
    pos = [R.sample(range(3, N), tt) for (N, ta), tt in zip(L, t)]
    u = attack(E, D, d, 0, 3, None, pos=pos)
    ok += u is not None and all(H(j, i, ap(E[j][i], u), 4) == tag(u, j, i) for j in range(1, 4) for i in pos[j])
print('late tags forged', ok, '/8')


# one stratum, b=32, dimension K=4, N=16, tau=4, 2^8 queries per point: true points over a code of four interleaved
# 8-bit rows, and when each candidate needs fresh queries
def trial(inter, seed):
    r = random.Random(seed)
    K, N, s = 4, 16, 8
    if inter:
        M = [[r.getrandbits(K * s) for _ in range(s)] for _ in range(N)]
        dim = K * s  # only row 0 varies
        ps = [np.array([H(seed, i, x, 4) == H(seed, i, 0, 4) for x in range(256)]) for i in range(N)]
        rows = [x for i in range(K) for x in M[i]]
        A = [(rows[z], 1 << z) for z in range(dim)]
        for c in range(dim):
            p = next((z for z in range(c, dim) if A[z][0] >> c & 1), None)
            if p is None:
                return None
            A[c], A[p] = A[p], A[c]
            for z in range(dim):
                if z != c and A[z][0] >> c & 1:
                    A[z] = (A[z][0] ^ A[c][0], A[z][1] ^ A[c][1])
        inv = lambda y: sum(par(A[c][1] & y) << c for c in range(dim))
        acc = np.zeros((1, N - K), dtype=np.int64)
        for i in range(K):
            tb = np.array([[ap(M[j], inv(x << (s * i))) for j in range(K, N)] for x in range(256) if ps[i][x]])
            acc = (acc[:, None, :] ^ tb[None]).reshape(-1, N - K)
        c = sum(ps[j][acc[1:, j - K]].astype(int) for j in range(K, N))
        return K + int(c.max())
    best = 0  # beyond K fixed points every candidate needs fresh queries; same budget 256*N
    for cand in range(256 * N // (N - K)):
        best = max(best, sum(H(seed, j, r.getrandbits(32), 4) == 0 for j in range(K, N)))
    return K + best


a = [x for x in (trial(1, s) for s in range(40)) if x]
g = [trial(0, s) for s in range(len(a))]
print(
    'true points of 16, 4096 queries: interleaved %.1f fresh queries %.1f' % (sum(a) / len(a), sum(g) / len(g)),
    'runs',
    len(a),
)
