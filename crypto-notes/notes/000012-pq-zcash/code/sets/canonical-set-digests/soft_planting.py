# Exact enumeration of soft planting (distribution, independence with marks, distribution of the marks) and of the
# information budget after one opening step; the last column is a control that reads the real oracle in place of the
# refreshed one, and should be far from 0
import itertools, math, random, collections as C

Y = 3
NP = 6
NS = 5
u = 1 / Y
wa = lambda i, a: math.log2(a + (1 - a) * 2**i) / a - (1 - a) * i / a if i > 0 else 0


def test(seed, a, A=6.0):
    r = random.Random(seed)
    f1 = [r.randrange(2) for s in range(NS)]
    f2 = {(s, y): 2 + r.randrange(2) for s in range(NS) for y in range(Y)}
    f3 = {(s, y, z): 4 + r.randrange(2) for s in range(NS) for y in range(Y) for z in range(Y)}
    dg = {
        k: r.randrange(4) if r.random() < 0.5 else k[3]
        for k in itertools.product(range(NS), range(Y), range(Y), range(Y))
    }
    pr = [r.random() + 0.1 for s in range(NS)]
    t = sum(pr)
    pr = [x / t for x in pr]

    def nxt(s, ys):
        return f1[s] if not ys else f2[(s, ys[0])] if len(ys) == 1 else f3[(s, ys[0], ys[1])]

    def run(s, H):
        ys = []
        ps = []
        for i in range(3):
            p = nxt(s, ys)
            ps.append(p)
            ys.append(H[p])
        return (s, tuple(ys)), ps

    pts = lambda W: [nxt(W[0], W[1][:i]) for i in range(3)]

    def pre(post):
        P = C.Counter()
        for W, p in post.items():
            for i in range(4):
                P[(W[0], W[1][:i])] += p
        return P

    def io(P, W, L):
        return [
            None if p in L else math.log2(Y * P[(W[0], W[1][: i + 1])] / P[(W[0], W[1][:i])])
            for i, p in enumerate(pts(W))
        ]

    Hs = list(itertools.product(range(Y), repeat=NP))
    J0 = C.defaultdict(C.Counter)
    for s in range(NS):
        for H in Hs:
            W, _ = run(s, H)
            J0[dg[(s,) + W[1]]][(W, H)] += pr[s] / len(Hs)
    J = C.defaultdict(C.Counter)
    LR = {}
    for d, j in J0.items():
        post = C.Counter()
        for (W, H), p in j.items():
            post[W] += p
        P = pre(post)
        for (W, H), p in j.items():
            w = [wa(i, a) for i in io(P, W, {})]
            for q, x in zip(pts(W), w):
                if x > 0:
                    c = (d, q, H[q])
                    J[c][(W, H)] += p * x / A
                    LR[(c, W)] = 4 * (x / A) * 2 * NP
            # dummy, then a public rule asks point 0
            c = (d, 'dum', H[0])
            J[c][(W, H)] += p * (1 - sum(w) / A)
            LR[(c, W)] = 4 * (1 - sum(w) / A) * 2
    mg = 0
    e1 = e2 = e3 = e4 = 0
    for c, j in J.items():
        L = {(0 if c[1] == 'dum' else c[1]): c[2]}
        Z = sum(j.values())
        post = C.Counter()
        for (W, H), p in j.items():
            post[W] += p / Z
        P = pre(post)
        for W, p in post.items():
            mg += Z * p * 2 ** (a * (sum(wa(i, a) for i in io(P, W, L) if i is not None) - math.log2(LR[(c, W)])))
        cache = {}

        def sp(H0):
            if H0 in cache:
                return cache[H0]
            st = [((s, ()), (), P[(s, ())]) for s in range(NS) if P[(s, ())] > 0]
            for i in range(3):
                n = []
                for (s, ys), mk, p in st:
                    q = nxt(s, ys)
                    if q in L:
                        n.append(((s, ys + (L[q],)), mk + (0,), p))
                        continue
                    Pi = [P[(s, ys + (y,))] / P[(s, ys)] for y in range(Y)]
                    k = min(1, Pi[H0[q]] * Y)
                    if k > 0:
                        n.append(((s, ys + (H0[q],)), mk + (0,), p * k))
                    ex = [max(x - u, 0) for x in Pi]
                    T = sum(ex)
                    if k < 1 - 1e-15:
                        for y in range(Y):
                            if ex[y] > 0:
                                n.append(((s, ys + (y,)), mk + (1,), p * (1 - k) * ex[y] / T))
                st = n
            o = []
            for W2, mk, p in st:
                H2 = list(H0)
                for q, y in zip(pts(W2), W2[1]):
                    H2[q] = y
                o.append((W2, tuple(H2), mk, p))
            cache[H0] = o
            return o

        for real in (0, 1):
            base = C.defaultdict(C.Counter)
            for (W, H), p in j.items():
                fr = [q for q in pts(W) if q not in L] if not real else []
                for ys in itertools.product(range(Y), repeat=len(fr)):
                    H0 = list(H)
                    for q, y in zip(fr, ys):
                        H0[q] = y
                    base[W][tuple(H0)] += p / Z / Y ** len(fr)
            jt = {W: C.Counter() for W in base}
            mar = C.Counter()
            m2 = C.Counter()
            for W, b in base.items():
                for H0, p in b.items():
                    for W2, H2, mk, x in sp(H0):
                        jt[W][(W2, H2, mk)] += p * x
                        mar[(W2, H2, mk)] += p * x
                        m2[(W2, H2)] += p * x
            tv = sum(abs(m2[k] - j[k] / Z) for k in set(m2) | set(j)) / 2
            if real:
                e4 += Z * tv
                continue
            e1 = max(e1, tv)
            e2 = max(e2, sum(abs(jt[W][k] - post[W] * mar[k]) for W in jt for k in mar) / 2)
            for (W2, H2, mk), p in mar.items():
                x = 1
                for i, m in zip(io(P, W2, L), mk):
                    k = 1 if i is None else 2 ** -max(i, 0)
                    x *= (1 - k) if m else k
                e3 = max(e3, abs(p / m2[(W2, H2)] - x))
    print(
        seed,
        a,
        "TV law %.1e indep %.1e marks %.1e | E2^{a(sum w-log Lik/Pi)}=%.3f | TV when reading the real oracle %.3f"
        % (e1, e2, e3, mg, e4),
        flush=True,
    )


for s, a in ((1, 0.25), (2, 0.6), (3, 0.15)):
    test(s, a)
