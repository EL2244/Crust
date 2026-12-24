# Part D on small parameters, by enumeration of all inputs and random bits, and the sizes and bounds quoted on the page.
# Distances are exact. To reach several copies, the outputs of one copy are first merged into classes on which all the
# distributions in play are proportional. This leaves every statistical distance between mixtures of products unchanged.
import random
import numpy as np
from fractions import Fraction as Fr
from itertools import product, combinations
from math import comb, ceil, log2, gcd
from functools import reduce

bits = lambda v, n: [v >> i & 1 for i in range(n)]
pack = lambda bs: sum(b << i for i, b in enumerate(bs))


def degree(table, n):
    # largest degree over F_2 of any bit of table[0..2^n), by the Moebius transform
    a = table.copy()
    for i in range(n):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1] ^= a[:, 0]
    return max(int(j).bit_count() for j in np.flatnonzero(a.reshape(-1)))


def classes(rows):
    # rows: integer weights of each distribution on the outputs, with equal sums; returns them on the merged outputs
    cl = {}
    for col in rows.T:
        if col.any():
            k = tuple(col // reduce(gcd, col))
            cl[k] = cl.get(k, 0) + col
    return np.array(list(cl.values()), dtype=object).T


def tensor(rows):
    return reduce(np.multiply.outer, rows)


def sd(p, q):
    return Fr(int(abs(p * q.sum() - q * p.sum()).sum()), int(2 * p.sum() * q.sum()))


# ---- Lemma D1 and Theorem D2
det = lambda p, q: p[0] & q[1] ^ p[1] & q[0]


def lock(n, t, b, y, P, k, c):
    # c: 4n+2 random bits; returns d, e, A, g, then M h_j, M r_j
    M = lambda p: (p[0] ^ y & p[1], t & p[0] ^ b & p[1])
    v = [c[2 * i : 2 * i + 2] for i in range(2 * n + 1)]
    A = P
    for j in range(n):
        A = A ^ det(v[2 * j], v[2 * j + 1])
    g = M(v[2 * n])
    return [t & y ^ b, t & (y ^ b ^ 1), A, g[0], g[1] ^ k] + [x for p in v[: 2 * n] for x in M(p)]


def read(n, o):
    a = o[2]
    for j in range(n):
        a = a ^ det(o[5 + 4 * j : 7 + 4 * j], o[7 + 4 * j : 9 + 4 * j])
    return o[0] & a ^ (o[0] ^ 1) & (o[4] ^ o[1] & o[3])


def first(n, tau, x, y, z, m, c):
    t = c[: tau - 1]
    mm = c[tau - 1 : 2 * tau - 2]
    b = c[2 * tau - 2 : 3 * tau - 2]
    c = c[3 * tau - 2 :]
    t = t + [reduce(lambda u, v: u ^ v, t, x)]
    mm = mm + [reduce(lambda u, v: u ^ v, mm, m)]
    w = 4 * n + 2
    return [lock(n, t[i], b[i], y, (b[i] ^ 1) & z ^ mm[i], b[i] & z ^ mm[i], c[w * i : w * i + w]) for i in range(tau)]


for tau, n in ((1, 1), (1, 2), (2, 1)):
    nv = 4 + tau * (4 * n + 5) - 2
    v = bits(np.arange(1 << nv), nv)
    out = first(n, tau, *v[:4], v[4:])
    assert (reduce(lambda u, o: u ^ read(n, o), out, 0) == v[0] & v[1] & v[2] ^ v[3]).all()
    print(
        'first gadget, tau',
        tau,
        'n',
        n,
        ': decodes on all 2^%d inputs and coins, degree' % nv,
        degree(pack([x for o in out for x in o]), nv),
    )
for n in (1, 2, 3):
    c = bits(np.arange(1 << 4 * n + 2), 4 * n + 2)
    par = list(product((0, 1), repeat=5))
    D = dict(zip(par, classes(np.array([np.bincount(pack(lock(n, *p, c)), minlength=1 << 4 * n + 5) for p in par]))))
    # the simulator's copy
    S = lambda d, t, v: 2 * D[0, 1, 0, v, 0] if d else D[t, 0, 0, 0, v] + D[t, 0, 0, 1, v]
    for tau in (1, 2, 3, 4):
        sh = lambda x: [s for s in product((0, 1), repeat=tau) if sum(s) % 2 == x]
        allb = sh(0) + sh(1)
        sim = [
            sum(tensor([S(d[i], t[i], v[i]) for i in range(tau)]) for d in allb for t in allb for v in sh(f))
            for f in (0, 1)
        ]
        real = {
            (x, y, z, m): sum(
                tensor([D[t[i], b[i], y, (b[i] ^ 1) & z ^ mm[i], b[i] & z ^ mm[i]] for i in range(tau)])
                for t in sh(x)
                for mm in sh(m)
                for b in allb
            )
            for x, y, z, m in product((0, 1), repeat=4)
        }
        e = max(sd(p, sim[a[0] & a[1] & a[2] ^ a[3]]) for a, p in real.items())
        lo = (
            max(
                sd(p, q)
                for a, p in real.items()
                for b, q in real.items()
                if a[0] & a[1] & a[2] ^ a[3] == b[0] & b[1] & b[2] ^ b[3]
            )
            / 2
        )
        bound = Fr(1, 2**tau) + Fr(tau, 2 * 4**n)
        assert lo <= e <= bound
        print(
            '  tau',
            tau,
            'n',
            n,
            ': distance to the simulator %.4f, bound %.4f, no simulator beats %.4f' % (e, bound, lo),
        )
for s in (40, 128):
    tau = s + 1
    n = next(n for n in range(999) if Fr(1, 2**tau) + Fr(tau, 2 * 4**n) <= Fr(1, 2**s))
    print('error 2^-%d: tau %d, n %d, %d output bits' % (s, tau, n, tau * (4 * n + 5)))


# ---- Theorem D3 with k = 2: K = F_4 as two bits (u, w), V = W = F_2
def mul4(a, b):
    return (a[0] & b[0] ^ a[1] & b[1], a[0] & b[1] ^ a[1] & b[0] ^ a[1] & b[1])


add = lambda a, b: (a[0] ^ b[0], a[1] ^ b[1])
sc = lambda s, a: (s & a[0], s & a[1])
det4 = lambda a, b, c, d: add(mul4(a, d), mul4(b, c))


def copy(x, y, zh, mh, ah, c):
    t, al = c[:2]
    H = [tuple(c[2 + 2 * i : 4 + 2 * i]) for i in range(4)]
    u = x ^ t
    MH = [add(sc(al, H[j]), sc(t, H[2 + j])) for j in (0, 1)] + [add(sc(y, H[j]), H[2 + j]) for j in (0, 1)]
    return [al ^ t & y] + [b for e in MH for b in e] + list(add((u, mh ^ (al ^ 1) & zh ^ u & ah), det4(*H)))


def simcopy(fh, ch, c):
    # 12 random bits: delta, t or u, a matrix, a pad
    H = [tuple(c[2 + 2 * i : 4 + 2 * i]) for i in range(4)]
    d, u = c[:2]
    live = [b for e in H for b in e] + list(add((u, fh ^ u & ch), det4(*H)))
    dead = [b for e in (sc(u, H[2]), sc(u, H[3]), H[2], H[3]) for b in e] + c[10:12]
    return [d] + [d & a ^ (d ^ 1) & b for a, b in zip(live, dead)]


c = bits(np.arange(1 << 10), 10)
par = list(product((0, 1), repeat=5))
rows = []
for x, y, zh, mh, ah in par:
    o = copy(x, y, zh, mh, ah, c)
    u, w = add(o[9:11], det4(*[tuple(o[1 + 2 * i : 3 + 2 * i]) for i in range(4)]))
    assert ((w ^ u & (y & zh ^ ah) == mh ^ x & y & zh) | (o[0] == 0)).all()
    assert o[0].sum() == 512 and ((o[0] == 0) & (pack(o[5:9]) == 0)).sum() == 32
    rows.append(4 * np.bincount(pack(o), minlength=1 << 11))
c = bits(np.arange(1 << 12), 12)
rows += [np.bincount(pack(simcopy(f, h, c)), minlength=1 << 11) for f, h in product((0, 1), repeat=2)]
D = dict(zip(par + list(product((0, 1), repeat=2)), classes(np.array(rows))))
v = bits(np.arange(1 << 18), 18)  # x y z m, zeta eta a a', ten coins; the share is v + r
print(
    'second gadget: a live copy gives its share, live 1/2, leaking 1/32, degree',
    degree(
        pack([v[1] & v[2] ^ v[6], v[1] & v[4] ^ v[7]] + copy(v[0], v[1], v[2] ^ v[4], v[3] ^ v[5], v[6] ^ v[7], v[8:])),
        18,
    ),
)


def rank(rows):
    rows = list(rows)
    r = 0
    while rows:
        p = rows.pop()
        if p:
            r += 1
            low = p & -p
            rows = [q ^ p if q & low else q for q in rows]
    return r


for Sh, r in (
    ([0b01, 0b01], 1),
    ([0b11, 0b10], 1),
    ([0b11, 0b10, 0b11], 1),
    ([0b011, 0b100, 0b110], 2),
    ([0b010, 0b101, 0b110], 2),
):
    # bit 0 of a row meets v
    tau = len(Sh)
    sh = lambda v, rr: [(row & (v | rr << 1)).bit_count() & 1 for row in Sh]
    R = range(1 << r)
    sets = [S for j in range(tau + 1) for S in combinations(range(tau), j)]
    leak = sum(Fr(1, 32) ** len(B) * Fr(31, 32) ** (tau - len(B)) for B in sets if rank(Sh[p] >> 1 for p in B) < len(B))
    fail = sum(Fr(1, 2**tau) for S in sets if rank(Sh[p] for p in S) == rank(Sh[p] >> 1 for p in S))
    e = 0
    for x, y, z, m in product((0, 1), repeat=4):
        real = []
        sim = []
        for cv, cr in product((0, 1), R):  # the output c
            real.append(
                sum(
                    tensor([D[x, y, a, b, g] for a, b, g in zip(sh(z, ze), sh(m, eta), sh(cv ^ y & z, cr ^ y * ze))])
                    for ze in R
                    for eta in R
                )
            )
            sim.append(sum(tensor([D[a, b] for a, b in zip(sh(x & y & z ^ m, eta), sh(cv, cr))]) for eta in R))
        e = max(e, sd(np.array(real), np.array(sim)))
    assert e <= leak
    print(
        '  sharing',
        [format(a, '0%db' % (r + 1)) for a in Sh],
        ': distance %.6f, bound %.6f, failure %.3f' % (e, leak, fail),
    )
for s, t, L in product((1, 2, 40, 128, 1000), repeat=3):
    tau = ceil(2.7 * (L + s + t + 5))
    r = ceil(tau * log2(33 / 32)) + s + 2
    assert Fr(33, 32) ** tau / 2**r <= Fr(1, 2 ** (s + 2)) and 2 ** (L + r) * Fr(3, 4) ** tau <= Fr(1, 2 ** (t + 2))
print(
    '(b): both means meet their bounds on the grid; 2.7 (log2(4/3) - log2(33/32)) = %.5f'
    % (2.7 * log2(4 / 3 * 32 / 33))
)
print(
    '(c): log2 privacy error %.2f, log2 failure %.2f, bits %d, ratio to the first gadget %.1f'
    % (log2(comb(78, 10)) - 170, log2(sum(comb(78, j) for j in range(10))) - 78, 78 * 41 + 70, 35733 / 3268)
)


# ---- the packed instances after Theorem D3, and the sizes after Proposition D6
def packed(k, tau, l, r):
    # privacy error, failure and bits of the gadget on packed Shamir sharing
    assert tau < 2 ** (k - 1)
    return (
        Fr(comb(tau, r + 1), 2 ** ((2 * k + 1) * (r + 1))),
        Fr(sum(comb(tau, j) for j in range(l + r)), 2**tau),
        tau * (5 * k + 1) + (l + r) * (k - 1),
    )


for s, t, L in product((1, 2, 40, 128, 300), repeat=3):
    k = next(k for k in range(2, 99) if 2 ** (k - 1) > 4 * (L + s) + 6 * t)
    l, r = ceil(L / (k - 1)), ceil(s / k)
    leak, fail, _ = packed(k, max(4 * (l + r), 6 * t), l, r)
    assert leak <= Fr(1, 2**s) and fail <= Fr(1, 2**t)
print('packed sharing: the stated parameters meet both bounds on the grid')
L, s, t = 128, 64 + 7 + 128, 7 + 40
leak, fail, size = packed(9, 148, 16, 13)
assert 16 * 8 >= L and leak <= Fr(1, 2**s) and fail <= Fr(1, 2**t)
tau = ceil(2.7 * (L + s + t + 5))
r = ceil(tau * log2(33 / 32)) + s + 2
print(
    "L %d, s %d, s' %d: k 9, tau 148, l 16, r 13 give log2 privacy error %.1f, log2 failure %.1f, bits %d; (b) takes %d"
    % (L, s, t, log2(leak.numerator) - log2(leak.denominator), log2(fail), size, 11 * tau + L + r)
)
# the gadgets, Q + sum m_j, and the free entries of the other columns
total = L * size + L + L * (L - 1) // 2
print('a program of %d nodes: %d bits, %.0f kB per answer over GF(4)' % (L, total, 2 * total / 8000))
print('tapes per member:', *('n %d t %d: %d;' % (n, u, comb(n - 1, u)) for n, u in ((3, 1), (9, 4), (21, 10))))


# ---- Corollary D4
def det2(N):
    return int(rank(pack(row) for row in N) == len(N))


for l in (1, 2, 3, 4):

    def tri(free, base):
        for vals in product((0, 1), repeat=len(free)):
            A = base.copy()
            for (i, j), b in zip(free, vals):
                A[i, j] = b
            yield A

    I = np.eye(l, dtype=int)
    up = [(i, j) for i in range(l) for j in range(i + 1, l)]
    R1 = list(tri(up, I))
    R2 = list(tri([e for e in up if e[1] == l - 1], I))
    H = list(tri([(i, j) for i in range(l) for j in range(i, l)], np.eye(l, k=-1, dtype=int)))
    level = [{N.tobytes() for N in H if det2(N) == d} for d in (0, 1)]
    for N in H:
        got = [(a @ N @ b % 2).tobytes() for a in R1 for b in R2]
        assert len(set(got)) == len(got) and set(got) == level[det2(N)]
print('R1 N R2 runs once through the level set of det N, for all N with l <= 4')
rng = random.Random(1)
n = 0
for _ in range(300):
    # l accepts, l+1 rejects
    l = rng.randrange(1, 6)
    nxt = [[rng.randrange(j + 1, l + 2) for _ in (0, 1)] for j in range(l)]
    for x in product((0, 1), repeat=l):
        A = np.eye(l + 2, dtype=int)
        j = 0
        for i in range(l):
            A[i, nxt[i][x[i]]] = 1
        while j < l:
            j = nxt[j][x[j]]
        N = A[:l, 1 : l + 1]
        assert det2(N) == (j == l)
        for r in product((0, 1), repeat=l - 1):
            r = (0,) + r + (1, 0)
            w = N @ np.array(r[1 : l + 1]) % 2
            n += 1
            assert all(w[i] == x[i] & (r[nxt[i][0]] ^ r[nxt[i][1]]) ^ r[i] ^ r[nxt[i][0]] for i in range(l))
print('300 random programs: det N = g and the formula for N r hold in', n, 'cases')


# ---- Lemma D5(b): the polynomials f_T X^j with T missing C span all those of degree <= 2t that vanish on C and at 0
def field(k, poly):
    def mul(a, b):
        r = 0
        for i in range(k):
            if b >> i & 1:
                r ^= a
            a <<= 1
            if a >> k:
                a ^= poly
        return r

    inv = lambda a: next(b for b in range(1, 1 << k) if mul(a, b) == 1)
    return mul, inv


for n, t, k, poly in ((3, 1, 2, 7), (5, 1, 3, 11), (5, 2, 3, 11), (7, 2, 3, 11), (7, 3, 3, 11), (9, 4, 4, 19)):
    mul, inv = field(k, poly)

    def fT(out):
        p = [1]
        for e in out:
            i = inv(e)
            p = [a ^ mul(i, b) for a, b in zip(p + [0], [0] + p)]  # times 1 + X/e
        return p

    for size in range(t + 1):
        for C in combinations(range(1, n + 1), size):
            rows = [
                [0] * j + fT(C + E) + [0] * (t - j)
                for E in combinations(set(range(1, n + 1)) - set(C), t - size)
                for j in range(1, t + 1)
            ]
            rk = 0
            for col in range(2 * t + 1):
                p = next((r for r in rows if r[col]), None)
                if p:
                    rk += 1
                    i = inv(p[col])
                    rows = [[a ^ mul(mul(r[col], i), b) for a, b in zip(r, p)] for r in rows if r is not p]
            assert rk == 2 * t - size
    print('n', n, 't', t, 'over GF(%d): rank 2t - |C| for every C' % 2**k)
