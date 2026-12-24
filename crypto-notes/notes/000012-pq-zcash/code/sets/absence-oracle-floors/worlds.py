# exact checks on random small worlds: potential identity, the two class-scan bounds, the divergence identity
import itertools, random, math
from collections import defaultdict

lg = math.log2
LE = lg(math.e)


def H(d):
    s = sum(d.values())
    return -sum(p / s * lg(p / s) for p in d.values() if p > 0)


def cond(pairs):  # H(a|b), pairs: list (a,b,p)
    j = defaultdict(float)
    m = defaultdict(float)
    for a, b, p in pairs:
        j[(a, b)] += p
        m[b] += p
    return H(j) - H(m)


def world(rng, P, sig, nX, N, nx, t, S, b, mode):
    memo = {}

    def r(key, mod):
        if key not in memo:
            memo[key] = rng.randrange(mod)
        return memo[key]

    rows = []
    for Hh in itertools.product(range(2**sig), repeat=P):
        for X in range(nX):
            tr = []
            for i in range(N):
                free = [p for p in range(P) if p not in [q for q, _ in tr]]
                p = free[r(('b', X, tuple(tr)), len(free))]
                tr.append((p, Hh[p]))
            d = (tr[-1][1] % 2**S) if mode else r(('d', X, tuple(tr)), 2**S)
            runs = []
            W = list(tr)
            for x in range(nx):
                pi = (tr[x % N][0] % 2**b) if mode else r(('p', x, X, tuple(tr)), 2**b)
                c = []
                for i in range(t):
                    free = [p for p in range(P) if p not in [q for q, _ in c]]
                    p = pi if (mode and i == 0 and pi in free) else free[r(('v', x, d, pi, tuple(c)), len(free))]
                    c.append((p, Hh[p]))
                    if (p, Hh[p]) not in W:
                        W.append((p, Hh[p]))
                runs.append((pi, tuple(c)))
            rows.append((X, tuple(W), d, runs, tuple(tr)))
    return rows


def check(seed):
    rng = random.Random(seed)
    sig = rng.choice([1, 2])
    P = rng.choice([4, 5]) if sig == 2 else rng.choice([5, 7])
    nX = rng.choice([2, 4, 6])
    N = rng.choice([2, 3])
    nx = rng.choice([2, 3, 4])
    t = rng.choice([1, 2])
    S = rng.choice([1, 2])
    b = rng.choice([1, 2, 3])
    mode = rng.random() < 0.5
    rows = world(rng, P, sig, nX, N, nx, t, S, b, mode)
    w = 1 / len(rows)
    de = 1 / sig
    I = math.ceil(math.log(nx) / math.log(1 + de))
    tau = [(1 + de) ** -i for i in range(I + 2)] + [0]

    def views(row):
        X, W, d, runs, tr = row
        cs = [(d,)]
        for i in range(I + 1):
            A = tuple(sorted(v for v in W if tau[i + 1] < sum(v in c for _, c in runs) / nx <= tau[i] + 1e-12))
            cs.append(cs[-1] + (A,))
        return cs

    V = [views(r) for r in rows]
    Phi = []
    f = []
    tc = []
    for i in range(I + 2):
        m = defaultdict(float)
        L = 0
        pr = []
        cl = 0
        for r, cs in zip(rows, V):
            c = cs[i]
            m[c] += w
            Ls = {v for A in c[1:] for v in A}
            L += w * len(Ls)
            for x, (pi, cc) in enumerate(r[3]):
                pr.append(((pi, cc), (c, x), w / nx))
                cl += w / nx * len([v for v in cc if v not in Ls])
        Phi.append(H(m) - sig * L)
        f.append(cond(pr) - sig * cl)
        tc.append(cl)
    bad = []
    for i0 in range(I + 1):
        rhs = (
            sum((tau[i] - tau[i + 1]) * (Phi[i] - Phi[i0]) for i in range(i0 + 1, I + 2))
            - 2.45 * tc[i0]
            - tc[i0] * lg(I + 1)
        )
        if f[i0] - f[I + 1] < rhs - 1e-9 or f[i0] > b + 1e-9:
            bad.append(('scan', i0))
    slack = min(
        f[i0] - f[I + 1] - sum((tau[i] - tau[i + 1]) * (Phi[i] - Phi[i0]) for i in range(i0 + 1, I + 2))
        for i0 in range(I + 1)
    )
    # potential identity at each level
    for i in range(I + 2):
        pw = defaultdict(float)
        for r, cs in zip(rows, V):
            for k in range(len(r[1]) + 1):
                pw[(cs[i], r[0], r[1][:k])] += w
        om = 0
        sg = 0
        pr = []
        for r, cs in zip(rows, V):
            Ls = {v for A in cs[i][1:] for v in A}
            pr.append((r[0], cs[i], w))
            for k, v in enumerate(r[1]):
                if v in Ls:
                    continue
                io = lg(pw[(cs[i], r[0], r[1][: k + 1])] / pw[(cs[i], r[0], r[1][:k])]) + sig
                sg += w * io
                if io > 0:
                    om += w * (io - LE * (1 - 2**-io))
        IX = lg(nX) - cond(pr)
        if abs(IX + sg - Phi[i]) > 1e-9 or IX + om > Phi[i] + 1e-9 or Phi[i] < -1e-9:
            bad.append(('potential', i))
    # divergence identity with W = builder only; bound on the early classes
    pr0 = []
    pr1 = []
    c0 = c1 = 0
    jw = defaultdict(float)
    jv = defaultdict(float)
    pW = defaultdict(float)
    for r in rows:
        pW[(r[0], r[4])] += w
        for x, (pi, cc) in enumerate(r[3]):
            v = (r[2], pi, cc)
            pr0.append((v, x, w / nx))
            pr1.append((v, (x, r[0], r[4]), w / nx))
            c0 += w / nx * len(cc)
            c1 += w / nx * len([u for u in cc if u not in r[4]])
            jw[(v, x, r[0], r[4])] += w / nx
            jv[(v, x)] += w / nx
    fB = cond(pr0) - sig * c0
    fW = cond(pr1) - sig * c1
    kl = sum(
        p * (lg(p / jv[(v, x)] / pW[(X, tr)]) - sig * len([u for u in v[2] if u in tr]))
        for (v, x, X, tr), p in jw.items()
    )
    if abs(fB - fW - kl) > 1e-9 or kl < -1e-9 or fW < -1e-9 or fB > b + S + 1e-9:
        bad.append('divergence')
    for i in range(I + 2):
        if fB - f[i] < -2 - (t - tc[i]) * lg(4 * t * P) - 1e-9:
            bad.append(('early', i))
    return bad, slack


nb = 0
neg = 0
mn = 9
for s in range(300):
    bad, sl = check(s)
    nb += len(bad)
    neg += sl < -1e-9
    mn = min(mn, sl)
    if bad:
        print(s, bad)
print('violations', nb, 'worlds where the scan bound fails without its loss terms', neg, 'least slack', round(mn, 3))
