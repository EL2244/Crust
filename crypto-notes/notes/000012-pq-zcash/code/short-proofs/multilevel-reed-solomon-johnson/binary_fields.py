# binary_fields.py: the rank-keeping hash and product multipliers over GF(8); uniqueness of fractions under short
# multipliers over GF(16)
import random, itertools

random.seed(2)


def field(m, poly):
    q = 1 << m
    T = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            r = 0
            x = a
            for i in range(m):
                if b >> i & 1:
                    r ^= x
                x <<= 1
                if x >> m:
                    x ^= poly
            T[a][b] = r
    return q, T, [0] + [T[a].index(1) for a in range(1, q)]


def rk(a):
    a = [r[:] for r in a]
    r = 0
    for c in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][c]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        v = I[a[r][c]]
        for j in range(r + 1, len(a)):
            if a[j][c]:
                f = T[T[a[j][c]][v]]
                a[j] = [x ^ f[y] for x, y in zip(a[j], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def pw(a, e):
    r = 1
    for _ in range(e):
        r = T[r][a]
    return r


def ev(f, x):
    r = 0
    for c in f[::-1]:
        r = T[r][x] ^ c
    return r


rv = lambda n: [random.randrange(q) for _ in range(n)]


def rmod(W, n, d):
    return rk([[pw(x, j) for x in range(n)] for j in range(d)] + W) - d


mx = lambda U, e, n: [[T[u[x]][pw(x, j)] for x in range(n)] for u in U for j in range(e)]


def ker(U, n, k, v):
    w = len(U)
    a = [[T[U[i][x]][pw(x, j)] for i in range(w) for x in range(n)] for j in range(v + 1)]
    a += [[pw(x, j) if l == i else 0 for l in range(w) for x in range(n)] for i in range(w) for j in range(k + v)]
    return len(a) - rk(a)


def mk(w, n, k, r):
    U = []
    D0 = rv(random.randrange(r + 1) + 1)
    D0[random.randrange(len(D0))] = 1
    for i in range(w):
        D = D0
        if random.random() < 0.3:
            D = rv(random.randrange(r + 1) + 1)
            D[random.randrange(len(D))] = 1
        P = rv(k + len(D) - 1)
        U.append([T[ev(P, x)][I[ev(D, x)]] if ev(D, x) else random.randrange(q) for x in range(n)])
    if random.random() < 0.3:
        U[random.randrange(w)][random.randrange(n)] = random.randrange(q)
    return U


q, T, I = field(3, 11)
N, ta, d = 5, 4, 3
bad = tot = 0
s = [lambda x: x, lambda x: T[x][x ^ 1], lambda x: T[T[x][x ^ 1]][T[x ^ 2][x ^ 3]]]
X = [[1] * q for c in range(8)]
for c in range(8):
    for b in range(3):
        if c >> b & 1:
            X[c] = [T[X[c][x]][s[b](x)] for x in range(q)]
for it in range(4000):
    g = [[x if random.random() < 0.6 else 0 for x in rv(N)] for _ in range(d)]
    if rk(g) < d:
        continue
    tot += 1
    a = []
    for i in range(d):
        for x in range(q):
            r = []
            for u in g:
                v = 0
                for c in range(N):
                    v ^= T[T[u[c]][pw(pw(2, c), i)]][X[c][x]]
                r += [T[v][X[j][x]] for j in range(ta)]
            a.append(r)
    bad += rk(a) < ta * d
print('hash GF(8), subspace basis, theta_c=2^c: tuples', tot, 'not onto', bad)
k, r = 2, 1
n = 6
N = 4
m = [0, 0, 0]
seen = [0, 0, 0]
H = []
for j in range(2):
    h = []
    for x in range(n):
        v = pw(x, j)
        for y in range(n):
            if y != x:
                v = T[v][I[x ^ y]]
        h.append(v)
    H.append(h)
for it in range(150):
    U = mk(4, n, k, r)
    nu = next((v for v in range(2) if ker(U, n, k, v)), 2)
    sy = []
    for u in mx(U, 3, n):
        t = []
        for h in H:
            v = 0
            for x in range(n):
                v ^= T[h[x]][u[x]]
            t.append(v)
        sy.append(t)
    p = 0
    for z in itertools.product(range(q), repeat=4):
        a = [
            [
                T[z[0]][sy[6 * i + t][l]]
                ^ T[z[1]][sy[6 * i + t + 1][l]]
                ^ T[z[2]][sy[6 * i + 3 + t][l]]
                ^ T[z[3]][sy[6 * i + 4 + t][l]]
                for l in range(2)
            ]
            for i in range(2)
            for t in range(2)
        ]
        p += q ** -rk(a)
    seen[nu] += 1
    m[nu] = max(m[nu], p / q**4 / [1, 2 / q, 4 / q**2][nu])
print('products GF(8): max prob/bound', [round(x, 3) for x in m], seen)
q, T, I = field(4, 19)
k, e, r, n = 2, 3, 4, 9
c = {}
for it in range(6000):
    U = mk(2, n, k, r)
    if it % 3 == 0:
        U[1] = [T[3][x] ^ y for x, y in zip(U[0], range(n))]
    nu = rmod(mx(U, e, n), n, k + e - 1)
    l = nu - rmod(mx(U, e - 1, n), n, k + e - 2)
    if nu > r:
        continue
    v = next((v for v in range(r + 1) if ker(U, n, k, v)), None)
    if v == 4:
        key = (l, ker(U, n, k, 4))
        c[key] = c.get(key, 0) + 1
print('uniqueness GF(16), |S|=9<k+2d=10, weight 4: (l, dimension of solutions): count', c)
