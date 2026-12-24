# bit planes against conjugates (Section 2), and the rank rule (Lemma 2), with controls
from linear import *
from fractions import Fraction as Fr
from functools import reduce
import hashlib

rng = random.Random(1)
# packing
K = F2k(4, 0b10011)
F2 = Fp(2)
m = 3
D = 3
mons = mons_tot(m, D)
C = cube(m)
k = 4
sub4 = [x for x in range(16) if K.mul(K.mul(x, x), K.mul(x, x)) == x]


def conj(z, j):
    for _ in range(j):
        z = [K.mul(x, x) for x in z]
    return z


bad_rank = bad_D = bad_rec = bad_sub = ctl = 0
N = 400
nontriv = 0
for it in range(N):
    pts = []
    for _ in range(rng.randrange(1, 5)):
        w = list(rng.choice(C))
        pool = rng.choice([sub4, list(range(16))])
        for i in rng.sample(range(m), rng.choice([1, 1, 2, 3])):
            w[i] = rng.choice(pool)
        pts.append(w)
    S2 = Span(F2)
    SK = Span(K)
    S1 = Span(K)
    for z in pts:
        v = ev(K, mons, z)
        one = Span(K)
        for b in range(k):
            S2.add([(x >> b) & 1 for x in v])
        for j in range(k):
            SK.add(ev(K, mons, conj(z, j)))
            one.add(ev(K, mons, conj(z, j)))
        S1.add(v)
        if all(x in sub4 for x in z) and one.dim() > 2:
            bad_sub += 1
    bad_rank += S2.dim() != SK.dim()
    ctl += S2.dim() != S1.dim()
    D2 = {w for w in C if S2.has(ev(F2, mons, w))}
    DK = {w for w in C if SK.has(ev(K, mons, w))}
    bad_D += D2 != DK
    nontriv += any(list(w) not in pts for w in D2)
    f = [[rng.randrange(2) for _ in mons] for _ in range(k)]
    pk = [sum(f[i][t] << i for i in range(k)) for t in range(len(mons))]
    dot = lambda c, v: reduce(lambda a, b: a ^ b, [K.mul(x, y) for x, y in zip(c, v)], 0)
    z = pts[0]
    M = Span(K)
    for j in range(k):
        val = conj([dot(pk, ev(K, mons, conj(z, j)))], (k - j) % k)[0]
        M.add(conj([1 << i for i in range(k)], (k - j) % k), [val])
    rec = [M.value([1 if t == i else 0 for t in range(k)], 1) for i in range(k)]
    bad_rec += rec != [[dot(f[i], ev(K, mons, z))] for i in range(k)]
print(
    "packing of",
    N,
    "rank",
    bad_rank,
    "Det",
    bad_D,
    "recover",
    bad_rec,
    "subfield",
    bad_sub,
    "unqueried-determined cases",
    nontriv,
    "control(no conjugates) differs",
    ctl,
)
# rank rule, exact
F = Fp(3)
m = 2
mons = mons_ind(m, 1)
C = cube(m)
allp = list(itertools.product(range(3), repeat=m))
codew = list(itertools.product(range(3), repeat=len(mons)))


def H(*a):
    return int(hashlib.sha256(repr(a).encode()).hexdigest(), 16)


def op(seed, om, hist, j):
    h = H(seed, om, hist, j)
    return ("P", C[(h >> 8) % 4], (h >> 16) % 3) if h % 3 == 0 else ("Q", allp[(h >> 8) % 9], None)


def lazy(seed, om, extra, steps=3):
    out = {}

    def go(S, hist, xh, j, pr, pend):
        if pend:
            v = ev(F, mons, allp[H(seed, "x", om, hist, xh) % 9])
            y = S.value(v, 1)
            for yy in ([y[0]] if y else range(3)):
                T = S.copy()
                T.add(v, [yy])
                go(T, hist, xh + (yy,), j, pr if y else pr / 3, pend - 1)
            return
        if j == steps:
            fs = [f for f in codew if all(sum(a * b for a, b in zip(r, f)) % 3 == t[0] for _, r, t in S.rows)]
            for f in fs:
                out[f] = out.get(f, 0) + pr / len(fs)
            return
        k, x, y0 = op(seed, om, hist, j)
        v = ev(F, mons, x)
        y = S.value(v, 1)
        nx = extra if j == 0 else 0
        if k == "P":
            if y:
                return
            T = S.copy()
            T.add(v, [y0])
            go(T, hist + (y0,), xh, j + 1, pr, nx)
        else:
            for yy in ([y[0]] if y else range(3)):
                T = S.copy()
                T.add(v, [yy])
                go(T, hist + (yy,), xh, j + 1, pr if y else pr / 3, nx)

    go(Span(F), (), (), 0, Fr(1), 0)
    return out


def formula(seed, om, f, extra, steps=3):
    S = Span(F)
    hist = ()
    npg = 0
    for j in range(steps):
        k, x, y0 = op(seed, om, hist, j)
        v = ev(F, mons, x)
        y = sum(a * b for a, b in zip(v, f)) % 3
        if k == "P":
            if S.has(v) or y != y0:
                return Fr(0)
            npg += 1
        S.add(v)
        hist += (y,)
        if j == 0:
            xh = ()
            for _ in range(extra):
                u = ev(F, mons, allp[H(seed, "x", om, hist, xh) % 9])
                S.add(u)
                xh += (sum(a * b for a, b in zip(u, f)) % 3,)
    return Fr(3**npg, 81)


bad = cells = ins = ctl = withp = 0
for seed in range(150):
    a = lazy(seed, 0, 0)
    b = lazy(seed, 0, 2)
    for f in codew:
        cells += 2
        bad += (a.get(f, 0) != formula(seed, 0, f, 0)) + (b.get(f, 0) != formula(seed, 0, f, 2))
        if b.get(f, 0):
            ins += a.get(f, 0) != b[f]
        ctl += a.get(f, 0) != b.get(f, 0)
    withp += any(v != Fr(1, 81) for v in a.values())
print(
    "rank rule cells",
    cells,
    "formula mismatches",
    bad,
    "insertion mismatches on unrefused",
    ins,
    "control (all runs)",
    ctl,
    "algorithms that program",
    withp,
)
