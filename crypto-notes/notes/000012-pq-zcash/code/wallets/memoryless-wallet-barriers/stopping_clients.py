# Exact checks of the download bounds with stopping clients, and of the order step for pair pads; standard library only
import math, random, itertools

lg = math.log2


def d(a, b):
    s = 0
    if a > 0:
        s += a * lg(a / b)
    if a < 1:
        s += (1 - a) * lg((1 - a) / (1 - b))
    return s


R = random.Random(7)
# download bounds with random entries (v drawn from K), both errors and stopping
ta = td = tb = va = vd = vb = 0
best = 0
for it in range(1500):
    U = R.choice([4, 5, 6])
    n = R.choice([2, 3])
    Q = 2
    nz = R.choice([0, 0, 0.05, 0.15])
    pv = [[(1 - nz if x == k else 0) + nz / U for x in range(U)] for k in range(U)]
    lam = R.choice([0, 0.03, 0.1])
    a = [[(1 - lam) / Q + (lam if k % Q == q else 0) for q in range(Q)] for k in range(U)]
    # reply bits: bit i says whether set S[q][i] meets M; client stops at first bit that clears it (adaptive) or reads
    # all
    L = R.choice([2, 3, 4, U])
    S = [
        [frozenset([i]) if L == U else frozenset(x for x in range(U) if R.random() < 0.35) for i in range(L)]
        for q in range(Q)
    ]
    ad = R.random() < 0.5
    slip = R.choice([0, 0, 0.05])

    def run(k, q, M):
        bits = []
        cl = False
        for i in range(L):
            b = any(x in S[q][i] for x in M)
            bits.append(b)
            if not b and k in S[q][i]:
                cl = True
                if ad:
                    break
        return (q, tuple(bits)), (1.0 if cl else slip)

    Ms = list(itertools.product(range(U), repeat=n))
    pM = U**-n
    law = [{} for _ in range(n + 1)]
    clr = [0] * (n + 1)
    D = [0] * (n + 1)
    l0v = {}
    tail = [0] * (L + 1)
    for M in Ms:
        for k in range(U):
            for q in range(Q):
                pi, c = run(k, q, M)
                for w in range(n + 1):
                    p = pM * a[k][q] * (1 / U if w == 0 else pv[k][M[w - 1]])
                    law[w][(M, pi)] = law[w].get((M, pi), 0) + p
                    clr[w] += p * c
                    D[w] += p * len(pi[1])
                p = pM * a[k][q] / U
                for b in range(len(pi[1])):
                    tail[b] += p
                for x in range(U):
                    l0v[(M, pi, x)] = l0v.get((M, pi, x), 0) + p * pv[k][x]
    eps = 1 - clr[0]
    eta = max(clr[1:])
    th = max(
        sum(max(0, p - law[j2].get(z, 0)) for z, p in law[j].items()) for j in range(1, n + 1) for j2 in range(1, n + 1)
    )
    ts = sum(max(0, p - law[0][(M, pi)] / U) for (M, pi, x), p in l0v.items())
    if 1 - eta - th > eps > 0:
        ta += 1
        va += min(D[1:]) < (n - 1) * d(1 - eta - th, eps) - 1e-9
        best = max(best, (n - 1) * d(1 - eta - th, eps) / min(D[1:]))
    for b in range(L + 1):
        if 0 < eps + tail[b] < 1 - eta - th - 1e-12:
            tb += 1
            vb += b < (n - 1) * d(1 - eta - th, eps + tail[b]) - 1e-9
    if 1 - eta > eps + ts > 0:
        td += 1
        vd += D[0] < n * d(1 - eta, eps + ts) - 1e-9
print('download (cases, violations): spent', ta, va, 'capped', tb, vb, 'key shown', td, vd, 'best ratio', best)
# pair pads: edge sets and orders for m<=5; in a safe layout at most one edge lacks a single-pair commitment
bad = 0
c = 0
for m in (3, 4, 5):
    P = list(itertools.combinations(range(m), 2))
    for r in range(1, min(len(P), 5) + 1):
        for E in itertools.permutations(P, r):  # order of last used coordinate
            # each end of each edge picks single (1) or shared-over-all-own-edges (0) commitment
            for bits in (
                itertools.product((0, 1), repeat=2 * r) if r <= 3 else [tuple(R.randint(0, 1) for _ in range(2 * r))]
            ):
                C = []
                for i, e in enumerate(E):
                    for s in (0, 1):
                        o = e[s]
                        held = frozenset([i]) if bits[2 * i + s] else frozenset(j for j, f in enumerate(E) if o in f)
                        C.append((o, held))
                safe = all(
                    not (o not in e and max(h) > i) or (len(h) == 1 and set(E[min(h)]) & set(e))
                    for i, e in enumerate(E)
                    for o, h in C
                )
                if safe:
                    c += 1
                    bad += sum(not any(h == {i} for o, h in C) for i in range(r)) > 1
print('pair pads: safe layouts', c, 'violations', bad)
