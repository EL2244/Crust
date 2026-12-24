# Exact probability of a bad challenge over F_7, as a ratio to the bound eps1 of Theorem 1, for eta = 1, 2, 3.
# For each parameter set, a hill climb looks for point sets that make the probability large. It runs once per seed.
import itertools, random
from math import comb
from fractions import Fraction as Fr
import numpy as np


def null(M, nc, p):
    M = [r[:] for r in M]
    piv = []
    r = 0
    for c in range(nc):
        q = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if q is None:
            continue
        M[r], M[q] = M[q], M[r]
        iv = pow(M[r][c], -1, p)
        M[r] = [x * iv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def good(S, r, k, s0, p):
    # exists p!=0 deg<=s0 with p*v_i = g_i deg<=s0+k-1 on S
    rows = []
    for a in range(r):
        d = s0 + k
        M = [[pow(x, i, p) for i in range(d)] + [v[a] * pow(x, i, p) % p for i in range(s0 + 1)] for x, v in S]
        R, pv = null(M, d + s0 + 1, p)
        rows += [row[d:] for row, c in zip(R, pv) if c >= d]
    return len(null(rows, s0 + 1, p)[1]) < s0 + 1 if rows else True


def eps1(n, r, k, e, s0, G):
    N = k + e - 1
    t = Fr(comb(n, N + s0 + 1), G ** (s0 + 1)) + Fr(1, G ** (r * e))
    for j in range(1, r):
        for sg in range(0, s0 - j * e + 1):
            t += Fr(comb(n, k - 1 + (j + 1) * min(sg + 1, e) + sg), G ** (j * e + sg))
    return t


def prbad(P, r, k, e, s0, p, etas, C):
    N = k + e - 1
    n = len(P)
    sub = set()
    for m in range(N + s0 + 1, n + 1):
        for S in itertools.combinations(P, m):
            if len({x for x, _ in S}) <= N + s0 or good(S, r, k, s0, p):
                continue
            M = [
                [pow(x, i, p) for i in range(N)] + [v[a] * pow(x, i, p) % p for a in range(r) for i in range(e)]
                for x, v in S
            ]
            R, pv = null(M, N + r * e, p)
            sub.add(tuple(tuple(row[N:]) for row, c in zip(R, pv) if c >= N))
    mask = [0] * len(C)
    for b, V in enumerate(sub):
        ok = np.ones(len(C), bool) if not V else ((C @ np.array(V).T) % p == 0).all(1)
        for i in np.nonzero(ok)[0]:
            mask[i] |= 1 << b
    d = {}
    for m in mask:
        if m:
            d[m] = d.get(m, 0) + 1
    cur = dict(d)
    out = {}
    for eta in range(1, max(etas) + 1):
        if eta > 1:
            nx = {}
            for a, x in cur.items():
                for b, y in d.items():
                    if a & b:
                        nx[a & b] = nx.get(a & b, 0) + x * y
            cur = nx
        out[eta] = Fr(sum(cur.values()), len(C) ** eta)
    return out


p = 7
total = 0
print('(r, k, e, s, n)  point sets tried  {eta: largest ratio to eps1}  [eps1 for eta = 1, 2, 3]')
for seed in (1, 2):
    random.seed(seed)
    print('seed', seed)
    for r, k, e, s0, n in [
        (2, 1, 1, 1, 7), (2, 1, 2, 2, 8), (2, 1, 2, 3, 8), (2, 2, 2, 2, 8), (3, 1, 1, 2, 8), (4, 1, 1, 2, 7),
        (2, 2, 1, 2, 8), (1, 1, 2, 1, 8), (1, 2, 3, 1, 8), (2, 1, 2, 1, 7), (3, 2, 1, 1, 7),
    ]:
        C = np.array(list(itertools.product(range(p), repeat=r * e)))
        best = {}
        tried = 0
        for rs in range(3):
            xs = list(range(p)) + [random.randrange(p) for _ in range(n - p)]
            P = [(x, tuple(random.choice([0, 0, 1, random.randrange(p)]) for _ in range(r))) for x in xs[:n]]
            sc = None
            for it in range(40):
                Q = P[:]
                i = random.randrange(n)
                v = list(Q[i][1])
                v[random.randrange(r)] = random.randrange(p)
                Q[i] = (Q[i][0] if random.random() < 0.9 else random.randrange(p), tuple(v))
                if len(set(Q)) < n:
                    continue
                o = prbad(Q, r, k, e, s0, p, (1, 2, 3), C)
                tried += 1
                total += 1
                for eta in o:
                    ra = o[eta] / eps1(n, r, k, e, s0, p**eta)
                    best[eta] = max(best.get(eta, 0), ra)
                    if ra > 1:
                        print("VIOL", r, k, e, s0, Q, eta)
                if sc is None or o[3] >= sc:
                    sc = o[3]
                    P = Q
        print(
            (r, k, e, s0, n),
            tried,
            {a: round(float(b), 3) for a, b in best.items()},
            [float(eps1(n, r, k, e, s0, p**a)) for a in (1, 2, 3)],
            flush=True,
        )
print('point sets tried in all, counting repeats:', total)
