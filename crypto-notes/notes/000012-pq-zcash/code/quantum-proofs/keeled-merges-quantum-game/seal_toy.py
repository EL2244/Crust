# Seal toy: backward erasure extractor, interleaved RS, cheaters; counts of bad folding challenges on sampled words
import random, itertools, collections

p = 257
g = 3


def dom(n):
    w = pow(g, 256 // n, p)
    return [pow(w, i, p) for i in range(n)]


ev = lambda c, x: sum(a * pow(x, i, p) for i, a in enumerate(c)) % p
enc = lambda c, L: [ev(c, x) for x in L]


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + x * y) % p
    return r


def idft(v, L, s=1):
    n = len(L)
    ni = pow(n, -1, p)
    si = pow(s, -1, p)
    return [ni * pow(si, i, p) * sum(v[j] * pow(L[j], -i, p) for j in range(n)) % p for i in range(n)]


def erase(rows, S, L, k):  # three transforms per row, one Z
    Z = [1]
    for j, x in enumerate(L):
        if j not in S:
            Z = mul(Z, [-x % p, 1])
    zl = enc(Z, L)
    C = [g * x % p for x in L]
    zc = [pow(v, -1, p) for v in enc(Z, C)]
    return [
        idft([a * b % p for a, b in zip(enc(idft([a * b % p for a, b in zip(r, zl)], L), C), zc)], L, g)[:k]
        for r in rows
    ]


fold = lambda M, a: [[((1 - a) * x + a * y) % p for x, y in zip(M[i], M[i + len(M) // 2])] for i in range(len(M) // 2)]
ip = lambda W, M: sum(x * y for a, b in zip(W, M) for x, y in zip(a, b)) % p
rnd = lambda m, k: [[random.randrange(p) for _ in range(k)] for _ in range(m)]
P = [(4, 32, 8), (2, 16, 4)]  # (m,n,k); m2*k2=k1


def run(kind, t, ag):
    W = rnd(4, 8)
    M = rnd(4, 8)
    W0 = W
    s = ip(W, M)
    if kind == 'false':
        s = (s + 1) % p
    s0 = s
    tr = []
    for lv, (m, n, k) in enumerate(P):
        L = dom(n)
        f = [enc(r, L) for r in M]
        keep = set(random.sample(range(n), ag[lv]))
        O = [enc(r, L) for r in rnd(m, k)]
        for j in range(n):
            if j not in keep:
                if kind == 'two':
                    for i in range(m):
                        f[i][j] = O[i][j]
                elif kind == 'cancel':
                    a = random.randrange(2, p)
                    d = random.randrange(1, p)
                    f[0][j] = (f[0][j] + a * d) % p
                    f[m // 2][j] = (f[m // 2][j] + (a - 1) * d) % p
                elif kind != 'honest':
                    for i in range(m):
                        f[i][j] = random.randrange(p)
        if lv:
            xs = [random.randrange(P[lv - 1][1]) for _ in range(t)]
            ga = random.randrange(p)
            w = W[0][:]
            for q, j in enumerate(xs):
                c = pow(ga, q + 1, p)
                w = [(a + c * pow(Lp[j], i, p)) % p for i, a in enumerate(w)]
                s = (s + c * fp[j]) % p
            W = [w[i * k : (i + 1) * k] for i in range(m)]
        F = f
        while len(M) > 1:
            # shift with two roots
            d = (s - ip(W, M)) % p
            r1, r2 = random.sample(range(2, p), 2)
            nn = (r1 * r2 + (1 - r1) * (1 - r2)) % p or 1
            a = random.randrange(p)
            M, W, F = fold(M, a), fold(W, a), fold(F, a)
            s = (ip(W, M) + d * pow(nn, -1, p) * (a - r1) * (a - r2)) % p
        tr.append((f, F[0], L, k))
        fp, Lp = F[0], L
        u = M[0]
        if lv + 1 < len(P):
            k2 = P[lv + 1][2]
            M = [u[i * k2 : (i + 1) * k2] for i in range(P[lv + 1][0])]
    c = enc(u, Lp)
    if ip(W, [u]) != s or any(c[j] != fp[j] for j in [random.randrange(len(Lp)) for _ in range(t)]):
        return 'rej'
    for f, F, L, k in tr[::-1]:
        c = enc(u, L)
        S = {j for j in range(len(L)) if c[j] == F[j]}
        if len(S) < k:
            return 'acc,nowit'
        Mx = erase(f, S, L, k)
        u = sum(Mx, [])
    return 'acc,wit' if ip(W0, Mx) == s0 else 'acc,nowit'


random.seed(1)
for kind, ag in (
    ('honest', (32, 16)),
    ('noise', (21, 11)),
    ('noise', (17, 9)),
    ('two', (17, 9)),
    ('two', (16, 8)),
    ('cancel', (21, 11)),
    ('cancel', (17, 9)),
    ('false', (32, 16)),
    ('noise', (7, 16)),
):
    print(kind, ag, 't=1', dict(collections.Counter(run(kind, 1, ag) for _ in range(500))), flush=True)
# bad challenges of the fold lemma, all of F_257 tried on 40 sampled words; n=16, k=2, two rows after the fold, d=15;
# bound 2e if 3e<d, n if 2e<d
L = dom(16)


def incode(rows, S):
    S = sorted(S)
    a, b = S[:2]
    return all(((r[b] - r[a]) * (L[j] - L[a]) - (r[j] - r[a]) * (L[b] - L[a])) % p == 0 for r in rows for j in S)


def bad(f, e):
    c = 0
    for al in range(p):
        F = fold(f, al)
        hit = 0
        for a, b in itertools.combinations(range(e + 2), 2):
            S = {
                j
                for j in range(16)
                if all(((r[b] - r[a]) * (L[j] - L[a]) - (r[j] - r[a]) * (L[b] - L[a])) % p == 0 for r in F)
            }
            if len(S) >= 16 - e and not incode(f, S):
                hit = 1
                break
        c += hit
    return c


for e in (4, 7):
    mx = 0
    for it in range(40):
        f = [enc(r, L) for r in rnd(4, 2)]
        T = random.sample(range(16), random.choice([e, e + 1, e + 2, 2 * e]))
        As = random.sample(range(2, p), random.choice([2, 4, 16]))
        for q, j in enumerate(T):
            a = As[q % len(As)]
            for i in range(2):
                d = random.randrange(1, p)
                f[i][j] = (f[i][j] + a * d) % p
                f[i + 2][j] = (f[i + 2][j] + (a - 1) * d) % p
        mx = max(mx, bad(f, e))
    print('e', e, 'max bad', mx, 'bound', 2 * e if 3 * e < 15 else 16, flush=True)
