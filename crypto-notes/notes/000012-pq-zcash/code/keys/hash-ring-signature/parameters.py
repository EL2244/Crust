# Challenge densities, error terms, reach of the quantum bound, and the cost of opening one tree twice.
# Sets s (small) and f (fast) are for profile P1, which aims at about 2^64 quantum queries. P2 aims at about 2^128.
# Brackets: log of the quantum queries at which the bound reaches 1 and, at P2, its value at 2^128; for ledgers, then
# rings.
import random, math
from math import log2, comb

random.seed(2)


def anc(t, l, D):
    n = t << l
    m = set()
    for j, y in enumerate(D):
        x = n - 1 + y * t + j
        while x > 0:
            m.add(x)
            x = (x - 1) // 2
    return m


def cop(m):
    return {s for s in ((x + 1 if x % 2 else x - 1) for x in m) if s not in m}


def pA(t, l, T, n):
    return sum(len(cop(anc(t, l, [random.getrandbits(l) for _ in range(t)]))) <= T for _ in range(n)) / n


S = {'s': (10, 12, 99), 'f': (15, 8, 93), 'P2': (21, 12, 216)}
lp = {k: log2(pA(*v, 200000)) for k, v in S.items()}
for k in S:
    print(k, 'log pA %.2f' % lp[k])
best = min((mb + mt, mb, mt) for mb in range(2, 400) for mt in range(3, 400) if comb(mb, 2) * comb(mt, 3) >= 2**32)
print('2^32 shape', best, comb(best[1], 2), comb(best[2], 3))
for nm, t, l, zD, z1, zX, K, F, nu in [
    ('s', 10, 12, 11, 12, 13, 128, 256, 256),
    ('f', 15, 8, 11, 12, 13, 128, 256, 256),
    ('P2', 21, 12, 12, 20, 20, 256, 384, 384),
    ('P2-392', 21, 12, 12, 20, 20, 256, 384, 392),
]:
    g = 8 * t
    e1 = log2(2 * comb(t, 2) + 5 * t * t) - z1 - K
    e2 = log2(6) - zD - t * l
    gm = log2(2 * t * g) - min(z1, zX) - F
    gs = 2 * log2(g) - zX - F
    e = max(e1, e2)
    o = []
    for G in (max(gm, gs - 52, 1 - nu), max(gs, 1 - nu)):
        lo, hi = 0, 200
        for _ in range(60):
            q = (lo + hi) / 2
            if 6 * (2 ** (2 * q + e) + 2 ** (3 * q + G)) > 1:
                hi = q
            else:
                lo = q
        o += [round(lo, 2), round(6 * (2 ** (256 + e) + 2 ** (384 + G)), 3) if K > 128 else None]
    # Theorem 5(b,c): epsilon, the larger of e1 and e2, plus the term for repeating a challenge
    a = log2(2**e + 2 ** (-zD - t * l))
    gr = max(zX, z1, zD - lp[nm[:2]])  # the longest grind, against a 32-bit counter
    print(
        nm,
        'per query in Theorem 5: %.2f; grind for an opening %.2f; no valid counter e^-%.0f'
        % (a, zD - lp[nm[:2]], 2 ** (32 - gr)),
    )
    print(
        nm,
        'e1 %.2f e2 %.2f meet %.2f share ring %.2f auth %d' % (e1, e2, gm, gs, -zD - t * l),
        o,
        'calls/note',
        8 * (3 * t * 2**l),
    )
# second opening of one tree: density of challenges whose co-path is known
for nm in 'sf':
    t, l, T = S[nm]
    r = []

    def samp():
        while 1:
            m = anc(t, l, [random.getrandbits(l) for _ in range(t)])
            if len(cop(m)) <= T:
                return m

    pool = [samp() for _ in range(6000)]
    for i in range(60):
        U = pool[2 * i] & pool[2 * i + 1]
        c = sum(U <= m for m in pool[120:])
        r.append(c / len(pool[120:]))
    r.sort()
    print(nm, 'fraction of allowed challenges openable after two openings: median', r[30], '10%', r[6], '90%', r[54])
k = 8
print('stateless random copy, repeat prob after j', [round(1 - math.perm(k, j) / k**j, 3) for j in (2, 3, 4)])
