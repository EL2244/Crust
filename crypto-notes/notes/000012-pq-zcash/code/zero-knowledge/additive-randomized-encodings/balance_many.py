# k-party balance test, replay and forced accept, formula encoding, group of truncated products
import random, itertools, sys, time
from collections import Counter
from fractions import Fraction as Fr
from math import comb, sqrt

R = random.Random(1)


def enc(p, g, n, k, i, v, V, Gm=None, co=None):
    D = k * n
    if co:
        A, r, G = co
    else:
        A = [R.randrange(1, p) for _ in range(n - (i > 1))]
        r = [R.randrange(p) for _ in range(n)]
        G = R.randrange(1, p)
    if Gm is not None:
        G = Gm
    A = list(A)
    pr = 1
    for e in A:
        pr = pr * e % p
    if i > 1:
        A.append(pow(g, v, p) * pow(pr, -1, p) % p)
    s = [1]
    for e in A:
        s = [(a - e * b) % p for a, b in zip(s + [0], [0] + s)]
    U = [0] * (D + 1)
    for e, w in zip(A, r):
        for j in range(D + 1):
            U[j] += w
            w = w * e % p
    if i == 1:
        U[0] += (-1) ** D * G * pow(g, v, p) * pow(pr, -1, p)
        U[D] -= G * pow(g, V, p)
    return s + [0] * (D - n), [u % p for u in U]


def add(p, x, y):
    D = len(x[0]) - 1
    s = [0] * (D + 1)
    for i, a in enumerate(x[0]):
        if a:
            for j in range(D + 1 - i):
                s[i + j] += a * y[0][j]
    return [c % p for c in s], [(a + b) % p for a, b in zip(x[1], y[1])]


dec = lambda p, x: sum(a * b for a, b in zip(reversed(x[0]), x[1])) % p


def tot(p, ys):
    x = ys[0]
    for y in ys[1:]:
        x = add(p, x, y)
    return x


# small fields, collisions everywhere
ok = T = 0
for p, g in ((5, 2), (7, 3), (11, 2)):
    for k, n in ((2, 1), (2, 2), (3, 2), (4, 3)):
        for _ in range(500):
            v = [R.randrange(p - 1) for _ in range(k)]
            V = R.choice([sum(v), R.randrange(p - 1)])
            z = dec(p, tot(p, [enc(p, g, n, k, i + 1, v[i], V) for i in range(k)]))
            T += 1
            ok += (z == 0) == ((sum(v) - V) % (p - 1) == 0)
print('small fields correct', ok, '/', T)
# exact distribution of the partial sum of parties 2,3 (k=3,n=2,p=5): distance to the simulator, against sqrt(2)*tau_2
# of Theorem 10
p, g, k, n = 5, 2, 3, 2


def law(i, v):
    L = Counter()
    for a in range(1, p):
        for r in itertools.product(range(p), repeat=2):
            y = enc(p, g, n, k, i, v, 0, co=([a], r, 1))
            L[tuple(y[0]), tuple(y[1])] += 1
    return L


def conv(a, b):
    L = Counter()
    for x, c in a.items():
        for y, d in b.items():
            z = add(p, x, y)
            L[tuple(z[0]), tuple(z[1])] += c * d
    return L


sd = lambda a, b: Fr(sum(abs(a[x] - b[x]) for x in set(a) | set(b)), 2 * sum(a.values()))
Ls = {(a, b): conv(law(2, a), law(3, b)) for a in range(4) for b in range(4)}
mix = {s: sum((Ls[a, (s - a) % 4] for a in range(4)), Counter()) for s in range(4)}
print(
    'H={2,3} max SD to simulator',
    max(float(sd(Counter({x: 4 * c for x, c in Ls[a, b].items()}), mix[(a + b) % 4])) for a, b in Ls),
    'bound',
    sqrt(2) * sqrt((p - 2) / comb(4, 2)) / 2,
)


# full size; p is a safe prime, so that g=4 has the large order that the balance test needs
def isp(n):
    if n % 2 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pg(a, b, p):
    a, b = a[:], b[:]
    while any(b):
        while not b[-1]:
            b.pop()
        c = pow(b[-1], -1, p)
        b = [u * c % p for u in b]
        while len(a) >= len(b):
            t = a.pop()
            for j in range(len(b) - 1):
                a[len(a) - len(b) + 1 + j] = (a[len(a) - len(b) + 1 + j] - t * b[j]) % p
        a, b = b, a
    return a


for lq, n, k, T in ((146, 205, 3, 10), (149, 206, 8, 4), (276, 398, 3, 4), (279, 399, 8, 2)):
    p = 2**lq - 1
    while not (isp(p) and isp(p // 2)):
        p -= 2
    g = 4
    ok = fa = rp = 0
    te = td = 0
    for it in range(T):
        v = [R.randrange(-(2**51) + 1, 2**51) for _ in range(k)]
        V = sum(v) + (it % 2)
        t = time.time()
        ys = [enc(p, g, n, k, i + 1, v[i], V) for i in range(k)]
        te += time.time() - t
        t = time.time()
        x = tot(p, ys)
        z = dec(p, x)
        td += time.time() - t
        ok += (z == 0) == (it % 2 == 0)
        fa += dec(p, tot(p, [enc(p, g, n, k, 1, v[0], V + 7, Gm=0)] + ys[1:])) == 0
        x2 = tot(p, [ys[1] if i == 1 else enc(p, g, n, k, i + 1, v[i], V) for i in range(k)])
        G = pg(x[0][::-1], x2[0][::-1], p)
        rp += len(G) == n + 1 and G[0] * (-1) ** n % p == pow(g, v[1], p)
    print(
        'lq',
        lq,
        'p=2^lq-',
        2**lq - p,
        'n',
        n,
        'k',
        k,
        'correct',
        ok,
        'forced accept',
        fa,
        'replay succeeds',
        rp,
        'of',
        T,
        flush=True,
    )
    print(
        'product test, k %d, kappa %d: encode %.0f ms a party, sum and decode %.0f ms'
        % (k, lq, te / T / k * 1e3, td / T * 1e3),
        file=sys.stderr,
    )


# formula encoding over F_2: all views of (x1*x2+x3)*x1 have a distribution depending only on the value
def E(f, u, w, x, co):
    if isinstance(f, int):
        return [tuple((a * x[f] + b) % 2 for a, b in zip(u, w))]
    d = len(u)
    op, a, b = f
    if op == '+':
        r = [next(co) for _ in range(d)]
        return E(a, u, r, x, co) + E(b, u, [(c - e) % 2 for c, e in zip(w, r)], x, co)
    rho = next(co)
    s = [next(co) for _ in range(d)]
    t = [next(co) for _ in range(d)]
    return E(a, [1] + s, [-rho % 2] + t, x, co) + E(
        b, u + [rho * c for c in u], [-c % 2 for c in s] + [(c - rho * e - h) % 2 for c, e, h in zip(w, s, t)], x, co
    )


f = ('*', ('+', ('*', 0, 1), 2), 0)
laws = {}
for x in itertools.product((0, 1), repeat=3):
    L = Counter(tuple(E(f, [1], [0], x, iter(c))) for c in itertools.product((0, 1), repeat=10))
    laws.setdefault((x[0] * x[1] + x[2]) * x[0] % 2, []).append(L)
print(
    'formula: one law per value',
    all(l == v[0] for v in laws.values() for l in v),
    'supports disjoint',
    not (set(laws[0][0]) & set(laws[1][0])),
)
# over F_2,F_3: exponent vectors map bijectively onto S_D
for p, D in ((2, 9), (3, 7)):
    mul = lambda a, b: tuple(sum(a[i] * b[j - i] for i in range(j + 1)) % p for j in range(D + 1))
    S = {(1,) + (0,) * D}
    for j in range(1, D + 1):
        if j % p:
            o = p
            while j * o <= D:
                o *= p
            h = tuple(int(i in (0, j)) for i in range(D + 1))
            pw = [(1,) + (0,) * D]
            for _ in range(o - 1):
                pw.append(mul(pw[-1], h))
            assert mul(pw[-1], h) == pw[0]
            S = {mul(a, b) for a in S for b in pw}
    print('group', p, D, len(S) == p**D)
