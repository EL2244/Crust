#!/usr/bin/env python3
"""The simulator for Varve keys (proofs/varve-keys.md, game 2 and Lemma 3), on a small matrix.

Run: python3 adaptive-seed-plant.py

It plants the values omega and the public vector t without the secret, and answers adaptive corruptions at four moments:
after the dealings, the squares, omega and t. Each run checks that each state handed out is valid and agrees with all that
was shown before, and that a real run under the true secret gives the same view. It does not compare distributions.
The controls drop the move of constants, or corrupt f + 1 parties.
Real: the field, the degrees f and 2f, streamed members, parts, the response Z, the extraction and the signs.
Ideal: streams and weights are drawn tables, all dealings are honest, and no batch is void.
Small: a 2 by 2 matrix over the field, two values of omega, two rows of the degree check and a tail of one value.
It takes about one minute.
"""
import random
from collections import Counter
p = 3329
inv = lambda a: pow(a % p, p - 2, p)
def add(a, b, c=1):
    n = max(len(a), len(b)); return [((a[i] if i < len(a) else 0) + c * (b[i] if i < len(b) else 0)) % p for i in range(n)]
def mul(a, b):
    o = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i + j] = (o[i + j] + x * y) % p
    return o
sc = lambda a, c: [x * c % p for x in a]
ev = lambda a, y: sum(c * pow(y, i, p) for i, c in enumerate(a)) % p
def deg(a):
    d = len(a) - 1
    while d >= 0 and a[d] == 0: d -= 1
    return d
trim = lambda a: tuple(a[:deg(a) + 1])
def lam(C):
    o = [1]
    for h in C: o = mul(o, [1, -inv(h) % p])
    return o
def solve(G, rhs):   # polynomials c_j with sum_j j^i c_j = rhs_i
    n = len(G); M = [[pow(j, i, p) for j in G] + [1 if i == t else 0 for t in range(n)] for i in range(n)]
    for c in range(n):
        k = next(r for r in range(c, n) if M[r][c]); M[c], M[k] = M[k], M[c]; v = inv(M[c][c]); M[c] = [x * v % p for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]: m = M[r][c]; M[r] = [(x - m * y) % p for x, y in zip(M[r], M[c])]
    out = {}
    for a, j in enumerate(G):
        o = [0]
        for i in range(n): o = add(o, rhs[i], M[a][n + i])
        out[j] = o
    return out
root = {x * x % p: x for x in range(1, 1665)}
def matrix(omega, n):   # the matrix that the values omega give
    r = random.Random(repr(omega)); return [[r.randrange(p) for _ in range(n)] for _ in range(n)]
class World:
    def __init__(w, N, rnd, n=2, m=2, k=2):
        w.f = f = (N - 1) // 3; w.A = sorted(rnd.sample(range(1, N + 1), rnd.randint(N - f, N)))   # the active parties deal and receive
        w.o = len(w.A) - f; w.n = n; w.m = m; w.k = k; w.rows = {"a": -(-(8 * n + m) // w.o), "z": -(-8 * n // w.o)}; R = lambda: rnd.randrange(p)
        w.F = {}; w.g = {}; w.stream = {}
        for at, i in enumerate(w.A):
            for kind, d in (("a", f), ("z", 2 * f)):
                w.F[i, kind] = [[R() if kind == "a" else 0] + [R() for _ in range(d)] for _ in range(w.rows[kind] + k)]
                w.g[i, kind] = [R() for _ in range(k + w.rows[kind] - 1)]
                J = [w.A[(at + a) % len(w.A)] for a in range(1, d + 1)]
                for j in w.A:
                    if j != i: w.stream[i, kind, j] = [ev(q, j) if j in J else R() for q in w.F[i, kind]]
        w.tail = [R() for _ in range(f + 1)]; w.shown = []
    def ext(w, kind, t):   # all places under the power 0, then under the power 1, and so on
        l, r = divmod(t, w.rows[kind]); o = [0]
        for j in w.A: o = add(o, w.F[j, kind][r], pow(j, l, p))
        return o
    def coef(w, c):
        o = [0]
        for t in range(4 * c, 4 * c + 4): o = add(o, w.ext("a", t), inv(2 * w.y[t]))
        return o
    def omega(w): return [w.ext("a", 8 * w.n + l) for l in range(w.m)]
    def public(w):
        v = []
        for (i, kind), Fs in w.F.items():
            v += [tuple((ev(q, j) - s) % p for q, s in zip(Fs, w.stream[i, kind, j])) for j in w.A if j != i]   # parts (0 if streamed)
            for a in range(w.k):
                z = Fs[w.rows[kind] + a]
                for b in range(w.rows[kind]): z = add(z, Fs[b], w.g[i, kind][a + b])
                v.append(trim(z))
        if "squares" in w.shown: v += [trim(add(mul(w.ext("a", t), w.ext("a", t)), w.ext("z", t))) for t in range(8 * w.n)]
        if "omega" in w.shown: v += [trim(q) for q in w.omega()]
        if "t" in w.shown: v += [trim(q) for q in w.tpoly()] + [trim(w.off())]
        return v
    def tpoly(w):
        out, M = [], matrix([q[0] for q in w.omega()], w.n)
        for r in range(w.n):
            o = w.coef(w.n + r)
            for c in range(w.n): o = add(o, w.coef(c), M[r][c])
            out.append(o)
        return out
    def off(w):
        o = sc(w.tail, -1)
        for c in range(w.n): o = add(o, add(w.coef(c), [2]), 5 ** c)
        return o
    def state(w, h):
        return ([[trim(q) for q in w.F[h, kind]] for kind in "az"], sorted((q, tuple(s)) for q, s in w.stream.items() if h in (q[0], q[2])), ev(w.tail, h))
    def valid(w, h):
        return all(deg(q) <= w.f for q in w.F[h, "a"]) and all(deg(q) <= 2 * w.f and q[0] == 0 for q in w.F[h, "z"])
    def move(w, j, kind, r, c):   # add polynomial c to dealer j's row r; streams follow, blinds cancel it in Z
        for row, q in [(r, c)] + [(w.rows[kind] + a, sc(c, -w.g[j, kind][a + r])) for a in range(w.k)]:
            w.F[j, kind][row] = add(w.F[j, kind][row], q)
            for h in w.A:
                if h != j: w.stream[j, kind, h][row] = (w.stream[j, kind, h][row] + ev(q, h)) % p
    def shift(w, C, nu):          # value t gains nu[t] at 0, nothing on C, and the opened squares stay
        L = lam(C); G = [j for j in w.A if j not in C][:w.o]; da = {t: sc(L, x) for t, x in nu.items()}; dz = {}
        for t in range(8 * w.n):
            a = w.ext("a", t); b = add(a, da.get(t, [0])); dz[t] = add(mul(a, a), mul(b, b), -1)
        for kind, d in (("a", da), ("z", dz)):
            for r in range(w.rows[kind]):
                for j, c in solve(G, [d.get(l * w.rows[kind] + r, [0]) for l in range(w.o)]).items(): w.move(j, kind, r, c)
    def clean(w, i, C):           # give dealer i true sharings of zero, and move its constants to dealers outside C and i
        L = lam(C); G = [j for j in w.A if j not in C and j != i][:w.o]
        for r in range(w.rows["z"]):
            c0 = w.F[i, "z"][r][0]; w.move(i, "z", r, sc(L, -c0))
            for j, c in solve(G, [sc(L, c0 * pow(i, e, p)) for e in range(w.o)]).items(): w.move(j, "z", r, c)
def run(N, seed, constants=True, extra=0):
    rnd = random.Random(seed)
    while True:
        w = World(N, rnd); sq = [ev(w.ext("a", t), 0) ** 2 % p for t in range(8 * w.n)]
        if all(sq): break
    w.y = [root[x] for x in sq]; eps = [rnd.choice([1, -1]) for _ in sq]                 # the true signs, unknown to the simulator
    co = [sum(eps[4 * c:4 * c + 4]) // 2 for c in range(2 * w.n)]
    ostar = [rnd.randrange(p) for _ in range(w.m)]; M = matrix(ostar, w.n)
    tstar = [(sum(M[r][c] * co[c] for c in range(w.n)) + co[w.n + r]) % p for r in range(w.n)]
    when = sorted(rnd.randrange(4) for _ in range(w.f + extra)); who = rnd.sample(w.A, w.f + extra); C = []; seen = {}
    def same(pub): return w.public()[:len(pub)] == pub and all(w.state(h) == s for h, s in seen.items())
    for phase, shown in enumerate((None, "squares", "omega", "t")):
        pub = w.public()
        if shown == "omega":      # the simulator reads ostar and tstar, and no sign
            w.shift(C, {8 * w.n + l: (x - q[0]) % p for l, (x, q) in enumerate(zip(ostar, w.omega()))})
            t0 = [q[0] for q in w.tpoly()]
            w.shift(C, {4 * (w.n + r): 2 * w.y[4 * (w.n + r)] * (tstar[r] - t0[r]) % p for r in range(w.n)})
            if [q[0] for q in w.omega() + w.tpoly()] != ostar + tstar or any(deg(q) > w.f for q in w.omega() + w.tpoly()): return "not planted"
        w.shown.append(shown)
        if not same(pub): return "view changed"
        for a, h in zip(when, who):
            if a == phase:
                pub = w.public()
                if constants and not w.valid(h):
                    if len([j for j in w.A if j not in C and j != h]) < w.o: return "no dealer left"
                    w.clean(h, C)
                if not same(pub): return "view changed"
                if not w.valid(h): return "invalid state"
                C.append(h); seen[h] = w.state(h)
    pub = w.public(); off0 = w.off()                                                       # the real run with the same view
    w.shift(C, {t: (eps[t] * w.y[t] - ev(w.ext("a", t), 0)) % p for t in range(8 * w.n)})
    w.tail = add(w.tail, add(w.off(), off0, -1))
    for j in w.A:
        if j not in C:
            for r in range(w.rows["z"]): w.move(j, "z", r, sc(lam(C), -w.F[j, "z"][r][0]))
    if not same(pub): return "real view differs"
    if not all(w.valid(j) for j in w.A) or deg(w.tail) > w.f: return "real run invalid"
    if [ev(w.coef(c), 0) for c in range(2 * w.n)] != [x % p for x in co]: return "wrong secret"
    return "ok"
count = lambda N, **k: dict(sorted(Counter(run(N, s, **k) for s in range(200)).items()))
for N in (4, 5, 7, 10):
    print(N, "simulator", count(N), "| control, no move of constants", count(N, constants=False), "| control, f + 1 corruptions", count(N, extra=1), flush=True)
