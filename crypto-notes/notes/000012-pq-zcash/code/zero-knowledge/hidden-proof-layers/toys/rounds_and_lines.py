#!/usr/bin/env python3
# Two toys over small fields. (1) Counts the bad challenges of a sumcheck round whose challenge also checks the final
# values (the tail).
# (2) Runs Get (Lemma 7) on a 2 x 2 matrix against five cheaters. Its mean draws are sample means, so they scatter
#     around the bound.
import random, itertools
from math import comb

random.seed(1)
# GF(2^8)
EX = [0] * 510
LG_ = [0] * 256
x = 1
for i in range(255):
    EX[i] = EX[i + 255] = x
    LG_[x] = i
    x ^= x << 1
    x = (x ^ 0x11B) if x & 256 else x
mu = lambda a, b: EX[LG_[a] + LG_[b]] if a and b else 0
iv = lambda a: EX[255 - LG_[a]]


def ev(P, x):
    r = 0
    for c in reversed(P):
        r = mu(r, x) ^ c
    return r


def pm(A, B):
    R = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            R[i + j] ^= mu(a, b)
    return R


def pa(A, B):
    n = max(len(A), len(B))
    return [(A[i] if i < len(A) else 0) ^ (B[i] if i < len(B) else 0) for i in range(n)]


xs = lambda L: __import__('functools').reduce(lambda a, b: a ^ b, L, 0)


def merged(m, sh, tr=400):
    worst = 0
    full = 0
    for _ in range(tr):
        c = [random.randrange(1, 256) for _ in range(m - 1)]
        c.append(1 ^ xs(c))
        a = [random.randrange(256) for _ in range(m)]
        b = [random.randrange(256) for _ in range(m)]
        l = random.randrange(256)
        cs = lambda P: xs(mu(c[u], ev(P, u)) for u in range(m))
        err = random.randrange(1, 256)
        v = cs(pm(a, b)) ^ l ^ err
        for st in range(3):
            # target err' = k*prod(X-r), degree 3m-2: choose a' from the top part, h from the rest, k from the sum rule
            if st == 0:
                Z = [1]
                for r in random.sample(range(256), sh + m - 1):
                    Z = pm(Z, [r, 1])
                top = Z[sh:]
                low = Z[:sh]
                t = cs(pa(low, pm(top, b)))
                if not t:
                    continue
                k = mu(err, iv(t))
                d = [mu(k, z) for z in top]
                a2 = pa(a, d)
                h = pa(pa(pm(a2, b), [l]), [mu(k, z) for z in low])
            elif st == 1:  # constant shift absorbed in h (works only if sh <= 2m-2)
                t = cs(pa([0] * sh + [1], b))
                if not t:
                    continue
                k = mu(err, iv(t))
                a2 = pa(a, [k])
                h = pa(pa(pm(a2, b), [l]), [0] * sh + [k])[: 2 * m - 1]
            else:
                a2 = a[:]
                h = [random.randrange(256) for _ in range(2 * m - 1)]
            h = (h + [0] * (2 * m))[: 2 * m - 1]
            h[0] = 0
            h[0] = v ^ cs(h)
            ok = sum(
                mu(ev([0] * sh + [1], x), ev(a, x) ^ ev(a2, x)) ^ mu(ev(a2, x), ev(b, x)) ^ l == ev(h, x)
                for x in range(256)
            )
            worst = max(worst, ok)
            full += ok == 256
    return worst, full


for m in (2, 3, 4):
    print(
        'merged round m',
        m,
        'bound',
        3 * m - 2,
        'worst roots, perfect',
        merged(m, 2 * m - 1),
        'control shift 2m-2',
        merged(m, 2 * m - 2),
    )
print(
    'exponents distinct',
    len({i + 3 * j for i in range(3) for j in range(3)}) == 9,
    'control x^2',
    len({i + 2 * j for i in range(3) for j in range(3)}),
)
# Get over F_p
p = 4099


def quad(pts):  # top coefficient through 3 points, and polynomial values
    (a, x), (b, y), (c, z) = pts
    d1 = (y - x) * pow(b - a, -1, p) % p
    d2 = (z - x) * pow(c - a, -1, p) % p
    q2 = (d2 - d1) * pow(c - b, -1, p) % p
    return (q2, (d1 - q2 * (a + b)) % p)


def get_toy(adv, m, tr):
    om = [random.randrange(p) for _ in range(4)]
    o2 = [random.randrange(p) for _ in range(4)]
    f = lambda w, a: (a[0] * (w[0] * a[2] + w[2] * a[3]) + a[1] * (w[1] * a[2] + w[3] * a[3])) % p
    bad = junk = draws = 0
    for _ in range(tr):
        a = [random.randrange(p) for _ in range(4)]
        y = adv(a, f, om, o2)
        if y is None:
            continue
        isj = y != f(om, a)
        junk += isj
        got = []
        for be in range(1, 9):
            d = [1, be, 1, be * be]
            S = []
            while len(S) < m:
                t = random.randrange(p)
                draws += 1
                z = adv([(s + t * u) % p for s, u in zip(a, d)], f, om, o2)
                if z is not None:
                    S.append((t, z))
            C = {}
            for (t1, z1), (t2, z2) in itertools.combinations(S, 2):
                if t1 and t2 and t1 != t2:
                    C.setdefault(quad([(0, y), (t1, z1), (t2, z2)]), set()).update((t1, t2))
            C = [k for k, s in C.items() if len(s) >= 3]
            if len(C) == 1:
                got.append((be, C[0][0]))
        if not isj:
            tv = lambda be: (om[0] + om[1] * be + om[2] * be * be + om[3] * be**3) % p
            er = sum(v != tv(be) for be, v in got)
            bad += (8 - len(got)) + 2 * er > 4
    return bad / tr, junk / tr, draws / tr


H = lambda a, s: hash((s,) + tuple(a)) % 10007 / 10007
for m in (6, 10):
    al = 2.75 / (m - 3)
    ze = (8 * comb(m, 3) + 12) / p
    for nm, adv in (
        ('other word, share 2.3/m', lambda a, f, o, o2: f(o, a) if random.random() < 2.3 / m else f(o2, a)),
        ('fixed sets', lambda a, f, o, o2: None if H(a, 1) < 0.7 else f(o, a) if H(a, 2) < 2.3 / m else f(o2, a)),
        ('noise', lambda a, f, o, o2: f(o, a) if H(a, 2) < 0.3 else random.randrange(p)),
        ('thin live', lambda a, f, o, o2: f(o, a) if a[0] % 64 == 0 else None),
        (
            'many words',
            lambda a, f, o, o2: (
                f(o, a) if H(a, 2) < 0.25 else f([(u + int(H(a, 3) * 3 + 1) * w) % p for u, w in zip(o, o2)], a)
            ),
        ),
    ):
        b, j, d = get_toy(adv, m, 600)
        print(
            'Get m',
            m,
            nm,
            'bad %.3f <= %.3f (al junk %.3f + ze %.3f); mean draws %.0f, bound on the mean %d'
            % (b, al * j + ze, al * j, ze, d, 2 * m * 4),
        )
