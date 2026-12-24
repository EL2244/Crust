# algebra at p=2^61-1, K=F_p[t]/(t^d-g): test identity, false hints at known points, shared join
import random

p = 2**61 - 1
T = 2**35


def run(d, h=96, v=8, N=120, k=12):
    g = next(g for g in range(2, 99) if pow(g, (p - 1) // d, p) != 1)

    def mul(a, b):
        o = [0] * (2 * d - 1)
        for i in range(d):
            for j in range(d):
                o[i + j] += a[i] * b[j]
        return tuple((o[i] + (g * o[i + d] if i + d < 2 * d - 1 else 0)) % p for i in range(d))

    def pw(a, e):
        r = (1,) + (0,) * (d - 1)
        while e:
            if e & 1:
                r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r

    inv = lambda a: pw(a, p**d - 2)
    add = lambda a, b: tuple((x + y) % p for x, y in zip(a, b))
    sc = lambda c, a: tuple(c * x % p for x in a)
    Z = (0,) * d
    rnd = lambda: tuple(random.randrange(p) for _ in range(d))

    def sm(it):
        s = Z
        for x in it:
            s = add(s, x)
        return s

    col = [{} for _ in range(v)]
    for _ in range(N):
        col[random.randrange(v)][random.randrange(h)] = T + random.randrange(T)
    R = [rnd() for _ in range(k + 4)]
    W = [[inv(((r[0] - x) % p,) + r[1:]) for x in range(h)] for r in R]
    S = [[sm(sc(P, w[x]) for x, P in c.items()) for c in col] for w in W]
    pr = [(random.randrange(h), random.randrange(v)) for _ in range(20)]
    y0 = 0
    x0 = next(iter(col[0]))
    pr.append((x0, y0))
    c = [0] * h
    D = [0] * h
    for x, y in pr:
        for x2, P in col[y].items():
            if x == x2:
                D[x] = (D[x] + P) % p
            else:
                t = P * pow(x - x2, -1, p) % p
                c[x] = (c[x] + t) % p
                c[x2] = (c[x2] - t) % p
    test = lambda i, c, D: sm(mul(S[i][y], W[i][x]) for x, y in pr) == add(
        sm(sc(c[x], W[i][x]) for x in range(h)), sm(sc(D[x], mul(W[i][x], W[i][x])) for x in range(h) if D[x])
    )
    n = len(R)
    print(
        'd',
        d,
        'g',
        g,
        'canonical passes',
        sum(test(i, c, D) for i in range(n)),
        'of',
        n,
        '; D zeroed passes',
        sum(test(i, c, [0] * h) for i in range(n)),
    )
    # known points: solve sum e_X W_i[X] = sum D_X W_i[X]^2 over F_p
    M = []
    for i in range(k):
        t = sm(sc(D[x], mul(W[i][x], W[i][x])) for x in range(h) if D[x])
        for j in range(d):
            M.append([W[i][x][j] for x in range(d * k)] + [t[j]])
    m = d * k
    for i in range(m):
        q = next(r for r in range(i, m) if M[r][i])
        M[i], M[q] = M[q], M[i]
        u = pow(M[i][i], -1, p)
        M[i] = [a * u % p for a in M[i]]
        for r in range(m):
            if r != i and M[r][i]:
                f = M[r][i]
                M[r] = [(a - f * b) % p for a, b in zip(M[r], M[i])]
    c2 = [(c[x] + (M[x][m] if x < m else 0)) % p for x in range(h)]
    print(
        '  false hint with D=0 passes at known points',
        sum(test(i, c2, [0] * h) for i in range(k)),
        'of',
        k,
        '; at others',
        sum(test(i, c2, [0] * h) for i in range(k, n)),
        'of',
        n - k,
    )
    # shared join
    ok = bad = 0
    for tr in range(20):
        mu = rnd()
        w = W[0]
        w2 = [mul(mu, a) for a in w]
        A = lambda u: [sm(sc(P, u[x]) for x, P in cc.items()) for cc in col]
        s1 = [rnd() for _ in w]
        s2 = [rnd() for _ in w]
        t1 = [add(a, sc(p - 1, b)) for a, b in zip(w, s1)]
        t2 = [add(a, sc(p - 1, b)) for a, b in zip(w2, s2)]
        a = [add(x, y) for x, y in zip(A(s1), A(t1))]
        b = [add(x, y) for x, y in zip(A(s2), A(t2))]
        ok += a == S[0] and all(mul(mu, x) == y for x, y in zip(a, b))
        a[0] = add(a[0], rnd())
        b[0] = add(b[0], rnd())
        bad += all(mul(mu, x) == y for x, y in zip(a, b))
    print('  shared join honest', ok, 'of 20; altered accepted', bad)


random.seed(1)
for d in (2, 3, 5):
    run(d)
