import math, random, hashlib

random.seed(1)
# the constant 1/2.7: a point seen in one run and in none of N sessions
print(
    "max N q(1-q)^N:",
    max(N * (1 / (N + 1)) * (N / (N + 1)) ** N for N in [1, 2, 3, 10, 100, 10**4, 10**6]),
    "<",
    1 / 2.7,
)
# mergeable sums: l=2, L=4, deg D=8 per variable, |H'|=16, p=257
p = 257
L = 4
D = 8
Hp = list(range(16))
H = Hp[:L]
lam = 3
co = [[random.randrange(p) for _ in range(D + 1)] for _ in range(D + 1)]
g = lambda a, b: sum(co[i][j] * pow(a, i, p) * pow(b, j, p) for i in range(D + 1) for j in range(D + 1)) % p


def O(salt, node, G):
    h = hashlib.sha256(repr((salt, node, G)).encode()).digest()
    return [h[i] % 16 for i in range(lam)]


def lowdeg(G):  # values on Hp of degree<=D ?
    v = list(G)
    for _ in range(D + 1):
        v = [(v[i + 1] - v[i]) % p for i in range(len(v) - 1)]
    return all(x == 0 for x in v)


def ver(s, node, val, pf):
    if len(node) == 2:
        return g(*node) == val
    G, ch = pf
    return (
        len(G) == len(Hp)
        and len(ch) == lam
        and lowdeg(G)
        and sum(G[y] for y in H) % p == val
        and all(ver(s, node + (y,), G[y], c) for y, c in zip(O(s, node, G), ch))
    )


tab = {(a, b): g(a, b) for a in Hp for b in Hp}


def merge(s, node, kids):  # kids: y->(val,pf); evaluates nothing
    G = tuple(kids[y][0] for y in Hp)
    return sum(G[y] for y in H) % p, (G, [kids[y][1] for y in O(s, node, G)])


ok = 0
win = 0
n = 4000
g = lambda a, b: tab[(a, b)]
for s in range(n):
    mid = {a: merge(s, (a,), {b: (tab[a, b], None) for b in Hp}) for a in Hp}
    val, pf = merge(s, (), mid)
    ok += ver(s, (), val, pf)
    Z = random.sample(Hp, D)  # wrong G agreeing on D points
    G = tuple((pf[0][y] + math.prod(y - z for z in Z)) % p for y in Hp)
    v2 = sum(G[y] for y in H) % p
    win += v2 != val and ver(s, (), v2, (G, [mid[y][1] for y in O(s, (), G)]))
assert not ver(s, (), v2, (G, [])) and not ver(s, (), val, (pf[0][:L], pf[1]))  # short lists are refused
print("mergeable sums: complete", ok / n, "one-query cheat", win / n, "bound", 2**-lam)
# design frame: lines over GF(5), n=5,d=1,K=25, Sig size 7; V asks one point: a symbol shared by two slots, or a private
# point of a random slot
n1 = 5
I = [[(u, (a + b * u) % n1) for u in range(n1)] for a in range(n1) for b in range(n1)]
K = len(I)
S = 7
M = 3
pos = [(u, w) for u in range(n1) for w in range(n1)]


def run(X):
    pts = set()
    for k in range(K):
        pts.add(('own', k, tuple(X[q] for q in I[k])))
    for q in pos:
        pts.add(('sym', q, X[q]))
    return pts


def vq(X, mode):
    if mode == 0:
        k = random.randrange(K)
        return ('own', k, tuple(X[q] for q in I[k]))
    q = random.choice(pos)
    return ('sym', q, X[q])


def fresh(fix):
    return {q: fix.get(q, random.randrange(S)) for q in pos}


for mode in (0, 1):
    for N0 in (0, 1):
        hit = 0
        T = 1500
        for _ in range(T):
            j = random.randrange(K)
            x = {q: random.randrange(S) for q in I[j]}
            D_ = set().union(*[run(fresh(x)) for a in range(M - 1)])
            z = vq(fresh(x), mode)
            if z in D_:
                pub = False
                for k in range(K):
                    if k == j or pub or not N0:
                        continue
                    cap = [q for q in I[k] if q in x]
                    xi = {q: x[q] for q in cap}
                    xk = {q: xi.get(q, random.randrange(S)) for q in I[k]}
                    pub = any(z in run(fresh(xk)) for a in range(M))
                hit += not pub
        print("design frame: mode", mode, "sessions", N0, "Pr event", round(hit / T, 3), "v/K", 1 / K)
