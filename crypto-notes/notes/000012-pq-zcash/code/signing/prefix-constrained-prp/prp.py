# toy of the one-key prefix-constrained PRP from an oracle and a keyed permutation (exhaustive bijection, key
# correctness, guessing tests)
# names: nt is the suffix length, ka is kappa, c2 is c on J, and in class P and the tests n is the value that the text
# calls m
import hashlib, random

IRR = {3: 0b1011, 16: 0x1002B}


class GF:
    def __init__(s, b):
        s.b = b
        s.m = IRR[b]

    def mul(s, x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            y >>= 1
            x <<= 1
            if x >> s.b:
                x ^= s.m
        return r

    def inv(s, x):
        r = 1
        e = (1 << s.b) - 2
        while e:
            if e & 1:
                r = s.mul(r, x)
            x = s.mul(x, x)
            e >>= 1
        return r

    def interp(s, pts, vals, x):
        r = 0
        for i, (p, v) in enumerate(zip(pts, vals)):
            n = v
            d = 1
            for j, q in enumerate(pts):
                if j != i:
                    n = s.mul(n, x ^ q)
                    d = s.mul(d, p ^ q)
            r ^= s.mul(n, s.inv(d))
        return r


def H(*a, bits=64):
    return int.from_bytes(hashlib.sha256(repr(a).encode()).digest()[:16], 'big') >> (128 - bits)


def perm(key, n, x, inv=False, R=10):  # swap-or-not keyed permutation on n bits
    rs = range(R * n // 2 + 20)
    rs = reversed(rs) if inv else rs
    for i in rs:
        K = H('sk', key, i, bits=n)
        y = x ^ K
        if H('sb', key, i, max(x, y), bits=1):
            x = y
    return x


class P:
    def __init__(s, b, nt, seed, from_t=True):
        s.b = b
        s.nt = nt
        s.F = GF(b)
        s.seed = seed
        s.ka = nt + 1
        s.from_t = from_t
        s.k = H('k', seed, bits=b)
        s.o = H('o', seed, bits=b)
        s.L = 2 * nt

    def J(s, t):
        return [1 + 2 * j + (((t >> j) & 1) if s.from_t else 0) for j in range(s.nt)]

    def split(s, x, n):
        return [(x >> (s.b * i)) & ((1 << s.b) - 1) for i in range(n)]

    def join(s, v):
        return sum(a << (s.b * i) for i, a in enumerate(v))

    def c(s, d):
        return s.split(perm(('s', s.seed), s.b * s.ka, d), s.ka)  # values at points 0,1,..,ka-1

    def at(s, c, x):
        return c[x] if x < s.ka else s.F.interp(list(range(s.ka)), c, x)

    def G(s, i, j):
        return H('G', s.seed, i, j)

    def D(s, i, j, v):
        return H('D', s.seed, i, j, v)

    def grp(s, keys, t):  # keys[i][j]
        return sum((sum(H('v', keys(i, j), t, bits=1) for j in s.J(t)) & 1) << i for i in range(s.b))

    def ev(s, d, u):
        c = s.c(d)
        t = perm(('u', H('kd', s.seed, d)), s.nt, u)
        J = s.J(t)
        c2 = [s.at(c, j) for j in J]
        m = dict(zip(J, c2))
        g = s.grp(s.G, t)
        w = g ^ s.grp(lambda i, j: s.D(i, j, m[j]), t) ^ c[0]
        n = g ^ s.o ^ (s.k & w)
        return t, w, perm(('z', n, t, w), s.b * s.nt, s.join(c2))

    def iv(s, t, w, z):
        g = s.grp(s.G, t)
        n = g ^ s.o ^ (s.k & w)
        J = s.J(t)
        c2 = s.split(perm(('z', n, t, w), s.b * s.nt, z, True), s.nt)
        m = dict(zip(J, c2))
        c0 = w ^ g ^ s.grp(lambda i, j: s.D(i, j, m[j]), t)
        c = [s.F.interp([0] + J, [c0] + c2, x) for x in range(s.ka)]
        d = perm(('s', s.seed), s.b * s.ka, s.join(c), True)
        return d, perm(('u', H('kd', s.seed, d)), s.nt, t, True)

    def key(s, d):
        c = s.c(d)
        K = [{}, {}]
        off = [0, 0]
        for i in range(s.b):
            ki = (s.k >> i) & 1
            oi = (s.o >> i) & 1
            off[ki] |= oi << i
            off[1 - ki] |= (oi ^ ((c[0] >> i) & 1)) << i
            for j in range(1, s.L + 1):
                K[ki][i, j] = s.G(i, j)
                K[1 - ki][i, j] = s.D(i, j, s.at(c, j))
        return (H('kd', s.seed, d), c, K, off)

    def own(s, a, t):  # holder's (w, n, c2) at t; uses public structure only
        kd, c, K, off = a
        v0 = s.grp(lambda i, j: K[0][i, j], t) ^ off[0]
        v1 = s.grp(lambda i, j: K[1][i, j], t) ^ off[1]
        return v0 ^ v1, v0, s.join([s.at(c, j) for j in s.J(t)])

    def cev(s, a, u):
        t = perm(('u', a[0]), s.nt, u)
        w, n, c2 = s.own(a, t)
        return t, w, perm(('z', n, t, w), s.b * s.nt, c2)


if __name__ == '__main__':
    for seed in range(2):
        S = P(3, 2, seed)
        im = set()
        for d in range(1 << 9):
            a = S.key(d) if d % 64 == 0 else None
            for u in range(4):
                y = S.ev(d, u)
                im.add(y)
                assert S.iv(*y) == (d, u)
                if a:
                    assert S.cev(a, u) == y
        print('seed', seed, 'b=3 nt=2: images', len(im), 'of', 1 << 11)
    # guessing test (control: one J for all t): flip bit i of w, guess k_i, aim at the holder's values on J; then (A)
    # repeat at another t, (B) evaluate the prefix found
    for from_t in (False, True):
        hitA = [0, 0]
        hitB = [0, 0]
        N = 0
        for seed in range(6):
            S = P(16, 5, 100 + seed, from_t)
            a = S.key(7)
            r = random.Random(seed)
            for i in range(0, 16, 4):
                N += 1
                for g in (0, 1):
                    right = int(g == ((S.k >> i) & 1))
                    ds = []
                    t1, t2 = r.sample(range(32), 2)
                    for t in (t1, t2):
                        w, n, c2 = S.own(a, t)
                        w2 = w ^ (1 << i)
                        n2 = n ^ (g << i)
                        ds.append(S.iv(t, w2, perm(('z', n2, t, w2), 80, c2)))
                    hitA[right] += ds[0][0] == ds[1][0]
                    u = (ds[0][1] + 1) % 32
                    t, w, z = S.ev(ds[0][0], u)
                    hitB[right] += (w ^ S.own(a, t)[0]) == (1 << i)
        print(
            'J from t' if from_t else 'fixed J',
            'trials',
            N,
            'same prefix twice (wrong,right guess)',
            hitA,
            'w near own (wrong,right)',
            hitB,
        )
