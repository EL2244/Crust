# counting bound at R, exhaustive over R: GF(q), M points, degree<D, one data row f, two test rows
import itertools, random
from math import comb

q, M, D = 13, 9, 2


def syn(S, f):
    s = 0
    for i in S:
        d = 1
        for j in S:
            if j != i:
                d = d * (i - j) % q
        s += f[i] * pow(d, -1, q)
    return s % q


sub = list(itertools.combinations(range(M), D + 1))
ix = {S: i for i, S in enumerate(sub)}
random.seed(1)
for u in (1, 2, 3):
    T = [[ix[S] for S in itertools.combinations(t, D + 1)] for t in itertools.combinations(range(M), D + u)]
    worst = 0
    mn = 99999
    for it in range(150):
        # structured adversary: piecewise codewords / sparse words
        def w():
            k = random.choice((1, 2, 3, 9))
            c = [(random.randrange(q), random.randrange(q)) for _ in range(k)]
            return [(lambda p: (p[0] + p[1] * x) % q)(random.choice(c)) for x in range(M)]

        f = w()
        a = [random.randrange(q) for _ in range(M)]
        m = [[(-random.choice(a[:3]) * f[x]) % q for x in range(M)] if it % 2 else w() for _ in range(2)]
        sf = [syn(S, f) for S in sub]
        sm = [[syn(S, g) for S in sub] for g in m]
        bad = set()
        for t in T:
            nz = [i for i in t if sf[i] or sm[0][i] or sm[1][i]]
            if nz:
                mn = min(mn, len(nz))
            i = next((i for i in t if sf[i]), None)
            if i is None:
                continue
            r = [(-sm[s][i] * pow(sf[i], -1, q)) % q for s in (0, 1)]
            if all((sm[s][j] + r[s] * sf[j]) % q == 0 for s in (0, 1) for j in t):
                bad.add(tuple(r))
        worst = max(worst, len(bad))
    print(
        'u',
        u,
        'max bad R',
        worst,
        'bound',
        comb(M, D + 1) / comb(D + u - 1, D),
        'min bad subsets',
        mn,
        'lower bound',
        comb(D + u - 1, D),
    )
