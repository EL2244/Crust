# Block fold against a rational pi: F=GF(2) polynomials as ints; all zeta; k2 even (R' non-reduced) and odd
import random, itertools

random.seed(1)


def mul(a, b):
    o = 0
    while b:
        if b & 1:
            o ^= a
        a <<= 1
        b >>= 1
    return o


def dm(a, b):
    q = 0
    d = b.bit_length()
    while a.bit_length() >= d:
        s = a.bit_length() - d
        q |= 1 << s
        a ^= b << s
    return q, a


def inv(a, M):
    r0, r1, s0, s1 = M, dm(a, M)[1], 0, 1
    while r1:
        q, r = dm(r0, r1)
        r0, r1, s0, s1 = r1, r, s1, s0 ^ mul(q, s1)
    assert r0 == 1
    return dm(s0, M)[1]


irr = lambda d: [m for m in range(1 << d, 2 << d) if all(dm(m, x)[1] for x in range(2, 1 << (d // 2 + 1)))]
sp = lambda f, k: sum(1 << (i * k) for i in range(f.bit_length()) if f >> i & 1)
blk = lambda f, c, k: sum(1 << i for i in range(f.bit_length()) if f >> (i * k + c) & 1)


def evK(f, z, M):
    o = 0
    for i in range(f.bit_length() - 1, -1, -1):
        o = dm(mul(o, z), M)[1] ^ (f >> i & 1)
    return o


D = 4
MK = irr(D)
M = MK[0]
zs = [next(z for z in range(16) if evK(m, z, M) == 0) for m in MK]
worst = 0
n = 0
for u, k2, Dp in itertools.product((1, 2, 3), (2, 3, 4), (4, 5, 6)):
    k1 = u * D
    k = k1 * k2
    Z = irr(Dp)
    # rank of h -> sum_j h(zeta_j) on the D lowest coefficients
    im = {0}
    for i in range(D):
        v = 0
        for z in zs[:u]:
            v ^= evK(1 << i, z, M)
        im |= {x ^ v for x in im}
    if k2 == 2 and Dp == 4:
        print('k1/D', u, 'low-coefficient omission image size', len(im), 'of', 1 << D)
    for _ in range(150):
        sg = random.randrange(4)
        d = random.randrange(sg + 1)
        p = 1 << d | random.getrandbits(d) if d else 1
        g = [random.getrandbits(k + sg) for _ in range(2)]
        nu = next(x for x in range(1, 2 << d) if dm(sp(x, k2), p)[1] == 0)
        co = dm(sp(nu, k2), p)[0]
        G = [[blk(mul(x, co), c, k2) for c in range(k2)] for x in g]
        assert all(y.bit_length() <= k1 + sg for x in G for y in x)
        B = [[random.getrandbits(k1) for c in range(k2)] for x in g]
        BG = 0
        for i in range(2):
            for c in range(k2):
                BG ^= mul(B[i][c], G[i][c])
        y = 0
        for z in zs[:u]:
            y ^= dm(mul(evK(BG, z, M), inv(evK(nu, z, M), M)), M)[1]
        top = {}
        for m in Z:
            R = sp(m, k2)
            t = 0
            for i in range(2):
                ps = 0
                for c in range(k2):
                    ps ^= sp(dm(B[i][c], m)[1], k2) << (k2 - 1 - c)
                t ^= mul(ps, g[i])
            top[m] = blk(dm(mul(t, inv(p, R)), R)[1], k2 - 1, k2)
            assert top[m] == dm(mul(BG, inv(nu, m)), m)[1]
        for _ in range(30):  # cheating h: h*nu-BG = multiple of several m
            e = 1
            for m in random.sample(Z, len(Z)):
                if mul(e, m).bit_length() <= 2 * k1 - 1:
                    e = mul(e, m)
            h = dm(mul(BG, inv(nu, e)), e)[1] if e > 1 else 0
            h ^= mul(e, random.getrandbits(2 * k1 - e.bit_length()))
            yy = 0
            for z in zs[:u]:
                yy ^= evK(h, z, M)
            if yy != y:
                n += 1
                w = Dp * sum(dm(h, m)[1] == top[m] for m in Z) / (2 * k1 - 2 + sg)
                assert w <= 1
                worst = max(worst, w)
print(n, 'false h, max passing zeta/(2k1-2+sig)', worst)
