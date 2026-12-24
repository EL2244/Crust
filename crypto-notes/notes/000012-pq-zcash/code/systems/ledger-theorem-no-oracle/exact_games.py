# Three bounds against exact values on small cases:
# (1) the marking game of Proposition 1, under the best adaptive strategy, in cases where the bound is below 1;
# (2) the charge E[N(2T0-n)] of Lemma 10 of ledger-theorem-extractor.md, under the best adaptive adversary;
# (3) Lemma 4(ii), expected against strict time, on random finders.
from functools import lru_cache
from fractions import Fraction as Fr
import random, math


# knowledge tree: node = (shown, children); children = known-unmarked edges. Edges under a shown edge never show. A run
# follows known edges, then fresh ones.
def game(D, m, R, J=1):
    def path(d, j):  # fresh path from depth d whose first mark is at depth j (None: no mark)
        if d == D:
            return (0, ())
        return (1, ()) if j == d else (0, (path(d + 1, j),))

    def moves(t, d):
        s, ch = t
        out = []
        if d < D:
            o = [((1, ch), m, s)]
            pr = 1 - m
            for j in list(range(d + 1, D)) + [None]:
                q = pr * m if j is not None else pr
                o.append(((s, tuple(sorted(ch + (path(d + 1, j),)))), q, 0))
                pr *= (1 - m) if j is not None else 1
            out.append(o)
            for i, c in enumerate(ch):
                for o in moves(c, d + 1):
                    out.append([((s, tuple(sorted(ch[:i] + (x,) + ch[i + 1 :]))), q, z) for x, q, z in o])
        return out

    @lru_cache(None)
    def V(t, r, j):
        if j == 0:
            return Fr(1)
        if r < j:
            return Fr(0)
        return max(sum(q * V(x, r - 1, j - z) for x, q, z in o) for o in moves(t, 0))

    return V((0, ()), R, J)


for D, m, R in ((2, Fr(1, 4), 3), (3, Fr(1, 6), 4), (4, Fr(1, 8), 4), (3, Fr(1, 10), 5), (5, Fr(1, 5), 4)):
    v = game(D, m, R)
    print('mark D', D, 'm', m, 'runs', R, 'best', float(v), 'bound', float(R * m), v <= R * m)
for D, m, R in ((3, Fr(1, 3), 4), (4, Fr(1, 4), 4), (3, Fr(1, 10), 5)):
    v = game(D, m, R, 2)
    print(
        'two repeats D', D, 'm', m, 'runs', R, 'best', float(v), 'bound', float((R * m) ** 2 / 2), v <= (R * m) ** 2 / 2
    )


def charge(T, p):
    V = [[0] * (T + 2) for _ in range(2)]
    for n in range(T, -1, -1):
        c = V[n % 2]
        x = V[(n + 1) % 2]
        for N in range(n + 1):
            c[N] = max(N * (2 * T - n), p * x[N + 1] + (1 - p) * x[N]) if n < T else N * T
    return V[0][0]


for T, p in ((64, 0.5), (256, 1 / 16), (1024, 1 / 64), (1024, 1 / 1024), (2048, 1 / 8)):
    v = charge(T, p)
    print('charge T', T, 'p', p, 'best/pT^2', round(v / (p * T * T), 4), 'bound', round(1 + math.sqrt(1 / (p * T)), 4))
R = random.Random(1)
worst = 9
for _ in range(600):
    K = R.randint(1, 4)
    ts = [R.randint(1, 40) for _ in range(K)]
    w = [R.random() ** 3 + 1e-3 for _ in range(K)]
    s = sum(w)
    w = [x / s for x in w]
    su = [R.random() ** 2 for _ in range(K)]
    th = sum(a * b for a, b in zip(ts, w))
    de = sum(a * b for a, b in zip(su, w))
    N = 600
    ph = [1.0] * (N + 1)
    for n in range(N + 1):
        ph[n] = sum(wi * (1 if ti > n else (1 - si) * ph[n - ti]) for ti, wi, si in zip(ts, w, su))
    L = max([L for L in range(0, N, 3) if sum(ph[n] * ph[L - n] for n in range(L + 1)) >= 0.5 * (L + 1)] or [0])
    if 0 < L < N - 5:
        worst = min(worst, th / de / L)
print(
    'expected to strict time: least (theta/delta)/L over 600 finders, one program with uniform n',
    round(worst, 4),
    '>= 0.7071',
)
