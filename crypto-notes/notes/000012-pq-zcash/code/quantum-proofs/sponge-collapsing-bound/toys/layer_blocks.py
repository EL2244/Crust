#!/usr/bin/env python3
# layer claims on the full block of a layer (all fillings of w cells around a fixed rest J): multiplicities, densities,
# S-or-1-S shape, norms of one or two moves into (+) and out of (-) the set S against F+ and F-. usage: layer_blocks.py
# seed runs
# ../README.md explains the labels R1, R2, C1, C2, IC and RC.
import numpy as np, random, sys
import scipy.sparse as sp

seed = int(sys.argv[1])
random.seed(seed)
np.random.seed(seed)


def paths(D, c, root, l):
    out = []
    fr = [((), root)]
    mask = (1 << c) - 1
    for _ in range(l):
        nf = [(p + (e,), e[1] & mask) for p, n in fr for e in D if e[0] & mask == n]
        out += [p for p, _ in nf]
        fr = nf
    return out


def nrm(M):
    if M.nnz == 0:
        return 0.0
    v = np.random.randn(M.shape[1])
    s = 0
    for _ in range(150):
        v /= np.linalg.norm(v)
        u = M @ v
        s = np.linalg.norm(u)
        v = M.T @ u
        if np.linalg.norm(v) < 1e-14:
            return s
    return s


viol = 0
mx = {}
runs = 0


def rec(k, v, b):
    global viol
    mx[k] = max(mx.get(k, 0), v / b if b else (9 if v > 1e-9 else 0))
    viol += v > b + 1e-9


for it in range(int(sys.argv[2])):
    r, c, s, w = random.choice(
        ((2, 2, 2, 3), (1, 3, 1, 3), (2, 2, 1, 3), (2, 3, 2, 2), (3, 2, 3, 2), (3, 3, 3, 2), (2, 4, 2, 2))
    )
    N = 1 << r + c
    mask = (1 << c) - 1
    cut = lambda y: y >> (r + c - s)
    l = random.randint(1, 3)
    root = random.randrange(1 << c)
    j = random.randint(0, 3 if N > 16 else 1)
    J = []
    caps = [root]
    while len(J) < j:
        x = random.randrange(1 << r) << c | (random.choice(caps) if random.random() < 0.6 else random.randrange(1 << c))
        y = random.randrange(N)
        if all(x != a and y != b for a, b in J):
            J.append((x, y))
            caps.append(y & mask)
    cells = []
    while len(cells) < w:
        if random.random() < 0.6:
            z = random.randrange(1 << r) << c | (
                random.choice(caps) if random.random() < 0.7 else random.randrange(1 << c)
            )
            ce = (0, z)
        else:
            z = random.randrange(N)
            if random.random() < 0.5:
                z = (z & ~mask) | random.choice(
                    [a & mask for a, _ in J] + [u & mask for d, u in cells if d == 0] + [root]
                )
            ce = (1, z)
        if ce not in cells and all(e[ce[0]] != z for e in J):
            cells.append(ce)
    X = [z for d, z in cells if d == 0]
    k = random.randint(1, 2)
    ds = set(random.sample(range(1 << s), k))
    if J and random.random() < 0.5:
        ds = {cut(random.choice(J)[1])} | set(list(ds)[: k - 1])
        k = len(ds)
    sp_ = {frozenset()}
    for d, z in cells:
        nw = set()
        for F in sp_:
            if any(e[d] == z for e in F):
                continue
            us = {e[1 - d] for e in F} | {e[1 - d] for e in J}
            nw |= {F | {(z, v) if d == 0 else (v, z)} for v in range(N) if v not in us}
        sp_ |= nw
    B = list(sp_)
    ix = {F: i for i, F in enumerate(B)}
    n = len(B)
    t = j + w
    nu = N / (N - 2 * t) if 4 * t <= N else None
    if nu is None:
        continue
    tau = t + w
    p = 2.0**-s
    g = 2.0**-c
    PP = [paths(J + list(F), c, root, l) for F in B]

    def isbad(P):
        a = [cut(q[-1][1]) for q in P]
        b = [root] + [q[-1][1] & mask for q in P if len(q) < l]
        return len(set(a)) < len(a) or len(set(b)) < len(b)

    bad = np.array([isbad(P) for P in PP])
    ty = [frozenset(q for q in P if cut(q[-1][1]) in ds) for P in PP]
    inI = lambda T: sorted(cut(q[-1][1]) for q in T) == sorted(ds)
    I = np.array([inI(T) for T in ty])
    ed = [[next((e for e in F if e[d] == z), None) for F in B] for d, z in cells]
    less = [np.array([ix[F - {e}] if e else i for i, (F, e) in enumerate(zip(B, E))]) for E in ed]
    R1, R2, C1, C2, RT, A, Bp = [], [], [], [], [], [], []
    tid = {}
    tn = np.array([tid.setdefault(T, len(tid)) for T in ty])
    for i, (d, z) in enumerate(cells):
        R = bad & ~bad[less[i]]
        leaf = np.array(
            [
                d == 0
                and e is not None
                and (e[1] & mask) not in {a & mask for a, _ in J} | {a & mask for a, _ in F} | {a & mask for a in X}
                for F, e in zip(B, ed[i])
            ]
        )
        R1.append(R & leaf)
        R2.append(R & ~leaf)
        S = np.array([any(e in q for q in T) for T, e in zip(ty, ed[i])])
        c1 = np.array([d == 0 and all(e not in q[:-1] for q in T) for T, e in zip(ty, ed[i])]) & S
        C1.append(c1)
        C2.append(S & ~c1)
        RT.append(~I & I[less[i]])
        assert (S == (tn != tn[less[i]])).all()
        eta = random.randrange(N) if random.random() < 0.9 else 0
        rows, cols, vals = [], [], []
        grp = {}
        for a, b in enumerate(less[i]):
            grp.setdefault(b, []).append(a)
        for b, m in grp.items():
            m = [b] + [a for a in m if a != b]
            dd = len(m) - 1
            assert dd == N - j - len(B[b])
            psi = np.full(dd + 1, -(dd**-0.5))
            psi[0] = 1
            K = np.eye(dd + 1) - np.outer(psi, psi)
            sg = np.array([0] + [(-1) ** bin(eta & ed[i][a][1 - d]).count('1') for a in m[1:]])
            M = K @ (sg[:, None] * K)
            rows += list(np.repeat(m, dd + 1))
            cols += list(np.tile(m, dd + 1))
            vals += list(M.ravel())
            mm = np.array(m)
            rec('dens R1', R1[i][mm].sum(), tau * (p + g) * N)
            rec('dens R2', R2[i][mm].sum(), tau * g * N)
            rec('dens C1', c1[mm].sum(), k * p * N)
            rec('dens C2', C2[i][mm].sum(), tau * g * N)
            rec('dens IC1', (c1 & I)[mm].sum(), p * N)
        M = sp.csr_matrix((vals, (rows, cols)), shape=(n, n))
        Co = M.tocoo()
        sel = tn[Co.row] == tn[Co.col]
        A.append(sp.csr_matrix((Co.data[sel], (Co.row[sel], Co.col[sel])), shape=(n, n)))
        D_ = lambda v: sp.diags(v.astype(float))
        Bp.append(D_(S) @ M @ D_(~S))
    rec('sum R1', sum(v.astype(int) for v in R1).max(), 2)
    rec('sum R2', sum(v.astype(int) for v in R2).max(), 4 * l)
    rec('sum RC1', sum((a & b).astype(int) for a, b in zip(RT, C1)).max(), 2)
    rec('sum RC2', sum((a & b).astype(int) for a, b in zip(RT, C2)).max(), 4 * l)
    rec('sum IC1', sum((I & b).astype(int) for b in C1).max(), k)
    rec('sum IC2', sum((I & b).astype(int) for b in C2).max(), 2 * k * l)
    for i in range(w):
        for i2 in range(w):
            if i != i2:
                for R in (R1[i], R2[i]):
                    df = R != R[less[i2]]
                    rec('shape', np.bincount(less[i2], df, n).max(), tau * (p + g) * N)

    def prod(L):
        M = L[0]
        for Y in L[1:]:
            M = Y @ M
        return M

    DI = D_(I)
    rp = (6 * nu * w * k * p) ** 0.5 + (12 * l * nu * w * tau * g) ** 0.5
    rm = (3 * nu * w * k * p) ** 0.5 + (6 * k * l * nu * w * tau * g) ** 0.5
    if n < 1500 or w == 2:
        one = lambda Z: sum(prod([DI] + A[:i] + [Z[i]] + A[i + 1 :]) for i in range(w))
        two = lambda Z, Y: sum(
            DI @ prod([DI] + A[:i] + [Z[i]] + A[i + 1 : i2] + [Y[i2]] + A[i2 + 1 :])
            for i in range(w)
            for i2 in range(i + 1, w)
        )
        Bm = [b.T.tocsr() for b in Bp]
        P1, M1 = one(Bp), one(Bm)
        rec('one move, I to I', nrm(DI @ P1) + nrm(DI @ M1), 0)
        rec('orth', nrm(P1.T @ M1), 0)
        rec('++ --', nrm(two(Bp, Bp)) + nrm(two(Bm, Bm)), 0)
        # sharper forms with measured one-cell norms
        n1 = max(nrm(D_(C1[i]) @ Bp[i] @ DI) for i in range(w))
        n2 = max(nrm(D_(C2[i]) @ Bp[i] @ DI) for i in range(w))
        q1 = max(nrm(Bm[i] @ D_(C1[i] & I)) for i in range(w))
        q2 = max(nrm(Bm[i] @ D_(C2[i] & I)) for i in range(w))
        a = (min(2, w) * w) ** 0.5 * n1 + (min(4 * l, w) * w) ** 0.5 * n2
        b = (min(k, w) * w) ** 0.5 * q1 + (min(2 * k * l, w) * w) ** 0.5 * q2
        rec('F+', nrm(P1), min(rp, a * 1.001))
        rec('F-', nrm(M1), min(rm, b * 1.001))
        rec('-+', nrm(two(Bp, Bm)), a * a * 1.001)
        rec('+-', nrm(two(Bm, Bp)), b * b * 1.001)
    runs += 1
print('seed', seed, 'runs', runs, 'violations', viol, {k: round(v, 2) for k, v in mx.items()})
