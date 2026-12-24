# Small illustrations of the arguments: the service of Corollary 5, the tester of Corollary 4, the rejection rule
# of Theorem 18, the constant of Lemma 1 and the swap of Theorem 19.
import random, math
from collections import Counter
from math import log2, exp


class O:
    def __init__(s, R):
        s.R = R
        s.t = {}
        s.log = None

    def __call__(s, *x):
        if s.log is not None:
            s.log.add(x)
        return s.t.setdefault(x, s.R.getrandbits(48))


class Patch:
    def __init__(s, g, p):
        s.g = g
        s.p = p
        s.log = set()

    def __call__(s, *x):
        s.log.add(x)
        return s.p[x] if x in s.p else s.g(*x)


# Why Corollary 5 keeps the points Y_0. A request holds (r, G(r)) and the service tests it. We count the requests
# that the service accepts when it answers its own points privately, and when it uses the true G throughout.
for rule in ('control: all points private', 'rule: points of the request kept'):
    acc = honest = 0
    for i in range(500):
        R = random.Random(i)
        G = O(R)

        def req():
            r = R.getrandbits(48)
            return (r, G('rq', r))

        def Mk(g, q):
            return ('ok', g('own', R.getrandbits(48))) if g('rq', q[0]) == q[1] and g('pid') is not None else None

        G.log = set()
        q = req()
        P = set(G.log)
        G.log = set()
        for _ in range(20):
            Mk(G, req())
        Z = set(G.log)
        G.log = None
        f = {}
        keep = Z if rule.startswith('control') else Z | P
        g = lambda *x: G(*x) if x in keep else f.setdefault(x, R.getrandbits(48))
        acc += Mk(g, q) is not None
        honest += Mk(G, q) is not None
    print('service,', rule, 'accepted', acc, '/500; on the true oracle', honest, '/500')
# Control, chain points not kept: chain of c entries (x,G(x)); service tests the entry the request names; N reruns
for c, N in ((1000, 20), (1000, 2000), (1000, 20000)):
    acc = 0
    for i in range(300):
        R = random.Random(i)
        Z = {R.randrange(c) for _ in range(N)}
        acc += R.randrange(c) in Z
    print(
        'chain points',
        c,
        'N',
        N,
        'accepted',
        acc,
        '/300; bound loses v/eN =',
        round(1 / (math.e * N), 5),
        '; m0/eN =',
        round(c / (math.e * N), 3),
    )


# The tester of Corollary 4. A release has a deterministic approval proof and a group stub of 7 digests.
# Modes: fresh points; a deterministic block proof (detseal); equal points; both releases' points posted (landed);
# a clock serving each session alone; a clock with fixed other wallets, each session under its own roots (cohort).
def run(mode, N=6, N2=40, tr=300):
    say = [0, 0]
    for i in range(tr):
        for b in (0, 1):
            R = random.Random(2 * i + b)
            G = O(R)
            x = R.getrandbits(48)
            sec = R.getrandbits(48)
            PR = O(R)
            ap = [PR('ap', sec, j) for j in range(3)]
            for j in range(3):
                G('a', x, *ap[: j + 1])
            coh = [R.getrandbits(48) for _ in range(7)]

            def pts(d):
                if mode == 'clock':
                    return [('g', j, hash((d[j], 0))) for j in range(7)]
                if mode == 'cohort':
                    return [('g', j, hash((d[j], coh[j]))) for j in range(7)]
                return [('g', x) + tuple(d[: j + 1]) for j in range(7)]

            def sess(fr):
                d = [PR('d', sec, fr, j) for j in range(7)]
                for p in pts(d):
                    G(*p)
                return d

            f0 = R.getrandbits(48)
            f1 = f0 if mode == 'equal' else R.getrandbits(48)
            O0, O1 = sess(f0), sess(f1)

            def UpV(g, d, extra=()):
                q = set()
                s = R.getrandbits(48) if mode != 'detseal' else hash(tuple(d))
                for p in (
                    pts(d) + [('a', x) + tuple(ap[: j + 1]) for j in range(3)] + [('nx', x), ('seal', s)] + list(extra)
                ):
                    g(*p)
                    q.add(p)
                return q

            both = pts(O0) + pts(O1) if mode == 'landed' else ()
            B = UpV(G, (O0, O1)[b], both)
            E = set().union(*[UpV(G, O0) for _ in range(N)])
            E2 = set()
            for _ in range(N2):
                d = [R.getrandbits(48) for _ in range(7)]
                g = Patch(G, {p: R.getrandbits(48) for p in pts(d)})
                UpV(g, d)
                E2 |= g.log
            say[b] += len(B & (E - E2)) > 0
    print('release tester', mode, 'says 0: i=0', say[0], ' i=1', say[1], '/', tr)


for m in ('fresh', 'detseal', 'equal', 'landed', 'clock', 'cohort'):
    run(m)
# Theorem 18. Rejection sampling of a planted point: total variation of accepted features to the honest distribution
R = random.Random(5)
M = 30
K = 400000


def pick(z, nf):
    z = sorted(z)
    i = sum(v < nf for v in z)  # nf between index i and i+1 (sentinel 0 at index 0)
    j = i if i % 3 else i + 1
    return None if j > len(z) else j


def feat(z, nf, j):
    z = [0] + sorted(z) + [1]
    g = (z[j + 1] - z[j - 1]) * M
    d = abs(z[j] - nf) * M
    return (min(int(g), 7), min(int(d * 2), 5), j % 3, nf < z[j])


h = Counter()
a = Counter()
a0 = Counter()
none = 0
acc = 0
for _ in range(K // 4):
    z = [R.random() for _ in range(M)]
    nf = R.random()
    j = pick(z, nf)
    if j is None:
        none += 1
    else:
        h[feat(z, nf, j)] += 1
for _ in range(K * 3):
    z = sorted(R.random() for _ in range(M - 1))
    nf = R.random()
    i = sum(v < nf for v in z)
    lo = z[i - 1] if i else 0
    hi = z[i] if i < M - 1 else 1
    if (i + 1) % 3 == 0:
        continue
    x = R.uniform(lo, hi)
    zz = z + [x]
    j = pick(zz, nf)
    if j != i + 1:
        continue
    a0[feat(zz, nf, j)] += 1
    if R.random() < (hi - lo) * M / 30:
        a[feat(zz, nf, j)] += 1
        acc += 1
tv = lambda p, q: sum(abs(p[k] / sum(p.values()) - q[k] / sum(q.values())) for k in set(p) | set(q)) / 2
print(
    'planted point: accept 1/',
    round(K * 3 / acc, 1),
    'TV to honest',
    round(tv(h, a), 3),
    'without gap weight',
    round(tv(h, a0), 3),
    'last gap',
    round(none / (K // 4), 4),
    '1/(M+1)',
    round(1 / (M + 1), 4),
    'lg 481e^-30',
    round(log2(481 * exp(-30)), 2),
)
# Lemma 1. Maximum over N of (1/(N+1)) (N/(N+1))^N e N
print(
    'Lemma 1, largest value of eN times the probability, N < 10^5:',
    max((1 / (N + 1)) * (N / (N + 1)) ** N * math.e * N for N in range(1, 10**5)),
)


# Theorem 19. Swap at height j of a growing note tree: the calls of a leaf's path and of its twin's trade answers, for
# every list of siblings.
# Later leaves may repeat inner nodes. Counts: all roots stay true; the swap read from the swapped table is the same (an
# involution on tables).
def swap(seed, named, d=4):
    R = random.Random(seed)
    G = O(R)
    j = R.randint(2, d - 1)
    i = R.randrange(4)
    a = [R.getrandbits(48) for _ in range(8)]
    tw = R.getrandbits(48)
    pt = lambda g, l, h, k: (h * named, node(g, l, h - 1, 2 * k), node(g, l, h - 1, 2 * k + 1))
    node = lambda g, l, h, k: 0 if k << h >= len(l) else l[k] if h == 0 else g(*pt(g, l, h, k))
    a += list(pt(G, a, j, 0)[1:]) + [R.getrandbits(48) for _ in range(6)]
    b = a[:i] + [tw] + a[i + 1 :]

    def pairs(g):
        s = {pt(g, a[:n], j, 0): pt(g, b[:n], j, 0) for n in range(i + 1, 17)}
        return {**s, **{y: x for x, y in s.items()}}

    s = pairs(G)
    G2 = lambda *x: G(*s.get(x, x))
    return all(node(G2, b[:n], d, 0) == node(G, a[:n], d, 0) for n in range(17)), pairs(G2) == s


for named in (1, 0):
    r = [swap(t, named) for t in range(300)]
    print(
        'swap, calls name their height' if named else 'swap, control: no height',
        'roots true',
        sum(x for x, _ in r),
        'involution',
        sum(y for _, y in r),
        '/300',
    )
