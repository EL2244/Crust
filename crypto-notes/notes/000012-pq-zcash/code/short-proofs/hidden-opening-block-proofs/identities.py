# Honest identities over GF(2^16): folded keel weights, rebuilding under a link, grid = sequential rounds, b-part
# closing.
import random, itertools

E = [0] * 131072
L = [0] * 65536
x = 1
for i in range(65535):
    E[i] = x
    L[x] = i
    x <<= 1
    x ^= 0x1002D * (x >> 16)
for i in range(65535, 131072):
    E[i] = E[i - 65535]
mu = lambda a, b: E[L[a] + L[b]] if a and b else 0
R = lambda: random.randrange(65536)


def ad(a, b):
    return [x ^ y for x, y in itertools.zip_longest(a, b, fillvalue=0)]


def pm(a, b):
    o = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                o[i + j] ^= mu(x, y)
    return o


def ev(a, y):
    r = 0
    for c in reversed(a):
        r = mu(r, y) ^ c
    return r


s = [[0, 1]]
for b in range(9):
    s.append(ad(pm(s[-1], s[-1]), s[-1]))


def X(I):
    o = [1]
    for b in range(I.bit_length()):
        if I >> b & 1:
            o = pm(o, s[b])
    return o


XS = [X(I) for I in range(256)]


def co(f):  # coefficients on X_I
    f = f[:]
    o = [0] * len(f)
    for I in range(len(f) - 1, -1, -1):
        c = f[I]
        o[I] = c
        if c:
            for j, y in enumerate(XS[I]):
                f[j] ^= mu(c, y)
    return o


def po(c):
    o = [0]
    for I, x in enumerate(c):
        o = ad(o, [mu(x, y) for y in XS[I]])
    return o


split = lambda f, c: [po(co(f)[a :: 1 << c] or [0]) for a in range(1 << c)]


def fold(P, u):
    f = P[0]
    for p, w in zip(P[1:], u):
        f = ad(f, pm(p, w))
    return f


ok = [0] * 4
for run in range(6):
    rho, cs, lk, j = 5, (2, 1, 1), (0, 1, 0), 4
    K1, Kt = 96, 160
    u = [[[R() for _ in range(j)] for a in range((1 << c) - 1)] for c in cs]
    pts = [[R(), R()]]
    pts.append([ev(s[cs[1]], y) for y in pts[0]])
    pts.append([R()])
    xi, nu = R(), R()
    ze = {
        (i, q, a): R()
        for i, c in enumerate(cs)
        for q in range(len(pts[i]))
        for a in range(1 << c)
        if a or not (i + 1 < 3 and lk[i + 1])
    }

    def terms(f):
        o = {}
        for i, c in enumerate(cs):
            P = split(f, c)
            for q, y in enumerate(pts[i]):
                for a in range(1 << c):
                    o[i, q, a] = ev(P[a], y)
            f = fold(P, u[i])
        o['f'] = ev(f, xi)
        return o

    def cl(t):
        v = mu(nu, t['f'])
        for k, z in ze.items():
            v ^= mu(z, t[k])
        return v

    W = [cl(terms(XS[J])) if J < K1 else 0 for J in range(Kt)]
    y = [R() for _ in range(rho)]
    D = W
    for b in range(rho):
        D = [mu(1 ^ y[b], D[2 * i]) ^ mu(y[b], D[2 * i + 1]) for i in range(len(D) // 2)]
    T = [1]
    for b in range(rho):
        T = pm(T, ad([1 ^ y[b]], [mu(y[b], c) for c in s[b]]))
    t = terms(T)
    ri = list(itertools.accumulate(cs))
    G = []
    for m in range(Kt >> rho):
        v = mu(mu(nu, t['f']), ev(XS[m], ev(s[rho - ri[-1]], xi)))
        for (i, q, a), z in ze.items():
            v ^= mu(mu(z, t[i, q, a]), ev(XS[m], ev(s[rho - ri[i]], pts[i][q])))
        G.append(v if m < K1 >> rho else 0)
    ok[0] += G == D
    t = terms(po([R() for _ in range(K1)]))
    g = 1
    for q, yy in enumerate(pts[0]):
        v = t[1, q, 0] ^ mu(yy, t[1, q, 1])
        for a in range(1, 4):
            v ^= mu(ev(u[0][a - 1], yy), t[0, q, a])
        g &= v == t[0, q, 0]
    ok[1] += g
    # eq rounds: c1,c2 of round 3 have degree <= 2 in each earlier coin (4th point predicted from 3)
    n = 4
    a = [R() for _ in range(16)]
    b = [R() for _ in range(16)]
    r = [R() for _ in range(n)]

    def msg(ys):
        A, B = a, b
        for w in ys:
            A = [mu(1 ^ w, A[2 * i]) ^ mu(w, A[2 * i + 1]) for i in range(len(A) // 2)]
            B = [mu(1 ^ w, B[2 * i]) ^ mu(w, B[2 * i + 1]) for i in range(len(B) // 2)]
        c1 = c2 = 0
        for i in range(2):
            e = r[3] if i else 1 ^ r[3]
            da, db = A[2 * i] ^ A[2 * i + 1], B[2 * i] ^ B[2 * i + 1]
            c1 ^= mu(e, mu(A[2 * i], db) ^ mu(B[2 * i], da))
            c2 ^= mu(e, mu(da, db))
        return c1, c2

    inv = lambda z: E[65535 - L[z]]
    nd = (0, 1, 2)
    lg = lambda i, z: mu(
        mu(z ^ nd[(i + 1) % 3], z ^ nd[(i + 2) % 3]), inv(mu(nd[i] ^ nd[(i + 1) % 3], nd[i] ^ nd[(i + 2) % 3]))
    )
    y1, y2 = R(), R()
    p = [0, 0]
    for i in range(3):
        for k in range(3):
            m_ = msg((nd[i], nd[k]))
            w = mu(lg(i, y1), lg(k, y2))
            p = [p[0] ^ mu(w, m_[0]), p[1] ^ mu(w, m_[1])]
    ok[2] += tuple(p) == msg((y1, y2))
    bb = 5
    H = [0]
    ip = 0
    for w in range(3):
        A = [R() for _ in range(bb)]
        B = [R() for _ in range(bb)]
        H = ad(H, pm(A, B[::-1]))
        for x_, y_ in zip(A, B):
            ip ^= mu(x_, y_)
    ok[3] += H[bb - 1] == ip
print('weights, rebuild, grid, closing of 6:', ok)
