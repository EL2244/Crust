# Lemma 2 (retries), computed exactly on tiny schemes, with and without closing.
# The lemma says that with closing, Pr[pass]/E[chi] is at least 1/2 at every view.
import random, itertools
from fractions import Fraction as F
from collections import defaultdict

n = 9
z = 2


# worlds: equally likely pairs (oracle, device view W); h[W]: the public key; G(W): the device's cells and values
def least_ratio(worlds, h, G, cont, z, close):
    worst = None

    def rec(ws, L):
        nonlocal worst
        if close:
            c = defaultdict(int)
            for f, W in ws:
                for x in G(W):
                    if x not in L:
                        c[x] += 1
            hv = [x for x in sorted(c) if c[x] * 2 * z > len(ws)]
            if hv:
                x = hv[0]
                for v in (0, 1):
                    s = [t for t in ws if t[0][x] == v]
                    if s:
                        rec(s, {**L, x: v})
                return
        post = defaultdict(int)
        for f, W in ws:
            post[W] += 1
        chi = 0
        pas = 0
        fs = defaultdict(int)
        for f, W in ws:
            y, C = cont(W, lambda x: f[x])
            chi += y and all(x in L for x in C if x in G(W))
            fs[f] += 1
        for f, m in fs.items():
            for W2, k in post.items():
                G2 = G(W2)
                y, C = cont(W2, lambda x: G2.get(x, f[x]))
                pas += m * k * (y and all(x in L for x in C if x in G2))
        if chi:
            r = F(pas, len(ws) * chi)
            worst = r if worst is None or r < worst else worst

    for pk in (0, 1):
        s = [t for t in worlds if h[t[1]] == pk]
        if s:
            rec(s, {})
    return worst


def trial(seed, close):
    R = random.Random(seed)
    skew = [R.choice([0, 0, 1, 2]) if R.random() < 0.5 else R.randrange(n) for _ in range(n)]
    g = {
        (w, a): (
            R.choice([x for x in range(n) if x != w])
            if R.random() < 0.6
            else (skew[w] if skew[w] != w else (w + 1) % n)
        )
        for w in range(n)
        for a in (0, 1)
    }
    h = {(w, a, b): R.randrange(2) if R.random() < 0.5 else b for w in range(n) for a in (0, 1) for b in (0, 1)}
    Ws = [(w, a, b) for w in range(n) for a in (0, 1) for b in (0, 1)]
    G = lambda W: {W[0]: W[1], g[W[0], W[1]]: W[2]}
    A = {W: R.randrange(n) if R.random() < 0.5 else R.choice([0, 1]) for W in Ws}
    Bm = {(W, x): R.randrange(n) for W in Ws for x in (0, 1)}
    ok = {(W, x, y): (R.random() < 0.5 if R.random() < 0.5 else x != h[W]) for W in Ws for x in (0, 1) for y in (0, 1)}
    chk = {W: R.choice([(0,), (1,), (0, 1)]) for W in Ws}

    def cont(W, f):
        a = A[W]
        x = f(a)
        b = Bm[W, x]
        y = f(b)
        return ok[W, x, y], {(a, b)[i] for i in chk[W]}

    worlds = []
    for f in itertools.product((0, 1), repeat=n):
        for w in range(n):
            a = f[w]
            b = f[g[w, a]]
            worlds.append((f, (w, a, b)))
    return least_ratio(worlds, h, G, cont, z, close)


for close in (True, False):
    res = [trial(s, close) for s in range(60)]
    print('random schemes: close', close, 'min pass/chi', float(min(r for r in res if r is not None)))
# A scheme that needs closing. With probability 9/10 the device reads cell 0 and shows pk=f(0); otherwise pk is a random
# bit.
# The continuation checks cell 0, and says yes if f(0)!=pk. W=(did the device read cell 0, pk).
worlds = [((f0,), (True, f0) if c < 9 else (False, bit)) for f0 in (0, 1) for c in range(10) for bit in (0, 1)]
for close in (True, False):
    r = least_ratio(
        worlds,
        {W: W[1] for f, W in worlds},
        lambda W: {0: W[1]} if W[0] else {},
        lambda W, f: (f(0) != W[1], {0}),
        1,
        close,
    )
    print('scheme that needs closing: close', close, 'min pass/chi', r)
