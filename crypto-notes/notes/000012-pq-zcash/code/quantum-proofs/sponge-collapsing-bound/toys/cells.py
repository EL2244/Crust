#!/usr/bin/env python3
# one-cell norms; sparsity claims on small records. Ratios (i), (ii): the two cell bounds; (iii): how far K moves a
# value.
import numpy as np, random

random.seed(1)


def cell(N, used, eta):
    vals = [y for y in range(N) if y not in used]
    d = len(vals)
    plus = np.zeros(d + 1)
    plus[1:] = d**-0.5
    bot = np.zeros(d + 1)
    bot[0] = 1
    psi = bot - plus
    K = np.eye(d + 1) - np.outer(psi, psi)
    O = np.diag([0] + [(-1) ** bin(eta & y).count('1') for y in vals]).astype(float)
    return vals, K, O, K @ O @ K


m1 = m2 = m3 = 0
cnt = 0
for N in (8, 16, 32, 64, 128):
    for _ in range(1500):
        t = random.randint(0, N // 4)
        eta = random.randrange(N)
        if random.random() < 0.5 and eta:  # hostile: used values all of one sign
            pool = [y for y in range(N) if bin(eta & y).count('1') % 2 == _ & 1]
            used = set(random.sample(pool, t))
        else:
            used = set(random.sample(range(N), t))
        vals, K, O, Op = cell(N, used, eta)
        d = len(vals)
        n = random.randint(1, max(1, d // random.choice((1, 2, 4, 8))))
        if random.random() < 0.5 and eta:
            sg = random.randint(0, 1)
            pool = [i for i, y in enumerate(vals) if bin(eta & y).count('1') % 2 == sg]
            idx = random.sample(pool, min(n, len(pool)))
        else:
            idx = random.sample(range(d), n)
        n = len(idx)
        if not n:
            continue
        S = np.zeros(d + 1)
        S[[i + 1 for i in idx]] = 1
        m1 = max(m1, np.linalg.norm(S[:, None] * (Op - O), 2) ** 2 / (3 * n / (N - 2 * t)))
        kcl = random.randint(1, n)
        cl = np.array([-1] * (d + 1))
        cl[[i + 1 for i in idx]] = [random.randrange(kcl) if random.random() < 0.5 else j for j in range(n)]
        off = S[:, None] * Op * S[None, :] * (cl[:, None] != cl[None, :])
        m2 = max(m2, np.linalg.norm(off, 2) / (2 * n / (N - 2 * t)))
        V = (
            np.concatenate(
                [
                    (np.eye(d + 1) - np.diag(np.eye(d + 1)[y])) @ K @ np.diag(np.eye(d + 1)[y]) @ K
                    for y in range(1, d + 1)
                ]
            )
            if N <= 32
            else None
        )
        if V is not None:
            m3 = max(m3, np.linalg.norm(V, 2) ** 2 / (2 / d))
        assert np.linalg.norm(Op, 2) < 1 + 1e-9 and abs(Op - Op.T).max() < 1e-12
        cnt += 1
print('cells', cnt, 'max ratio (i)', round(m1, 4), '(ii)', round(m2, 4), '(iii)', round(m3, 4))


def paths(D, c, root, l):
    out = []
    fr = [((), root)]
    mask = (1 << c) - 1
    for _ in range(l):
        nf = []
        for p, n in fr:
            for e in D:
                if e[0] & mask == n:
                    nf.append((p + (e,), e[1] & mask))
        out += [p for p, _ in nf]
        fr = nf
    return out


def bad(D, c, root, l, cut, inner=True):
    P = paths(D, c, root, l)
    mask = (1 << c) - 1
    a = [cut(p[-1][1]) for p in P]
    b = [root] + [p[-1][1] & mask for p in P if len(p) < l]
    return len(set(a)) < len(a) or (inner and len(set(b)) < len(b))


def typ(D, c, root, l, cut, ds):
    return frozenset(p for p in paths(D, c, root, l) if cut(p[-1][1]) in ds)


def inI(ty, cut, ds):
    return sorted(cut(p[-1][1]) for p in ty) == sorted(ds)


viol = 0
n = 0
neg = 0
mx = [0] * 4
seen = [0] * 3
for r, c, s in ((2, 2, 2), (2, 3, 2), (3, 2, 2), (3, 3, 3), (2, 4, 1), (4, 2, 3), (1, 4, 1), (3, 4, 3)):
    N = 1 << r + c
    cut = lambda y: y >> (r + c - s)
    mask = (1 << c) - 1
    for _ in range(2500):
        l = random.randint(1, 4)
        root = random.randrange(1 << c)
        j = random.randint(0, 5)
        J = []
        caps = [root]
        while len(J) < j:  # biased to chains
            x = random.randrange(1 << r) << c | (
                random.choice(caps) if random.random() < 0.7 else random.randrange(1 << c)
            )
            y = random.randrange(N)
            if all(x != a and y != b for a, b in J):
                J.append((x, y))
                caps.append(y & mask)
        k = random.randint(1, min(2, 1 << s))
        pool = list({cut(y) for _, y in J})
        ds = (
            set(random.sample(pool, min(k, len(pool))))
            if pool and random.random() < 0.8
            else set(random.sample(range(1 << s), k))
        )
        k = len(ds)
        fw = random.random() < 0.5
        if fw:
            x = random.randrange(1 << r) << c | random.choice(caps)
            if any(x == a for a, _ in J):
                continue
            E = [(x, y) for y in range(N) if all(y != b for _, b in J)]
        else:
            y = random.randrange(N)
            if random.random() < 0.5 and J:
                y = (y & ~mask) | (random.choice(J)[0] & mask)
            if any(y == b for _, b in J):
                continue
            E = [(x, y) for x in range(N) if all(x != a for a, _ in J)]
        n += 1
        p = N >> s
        g = 1 << r
        one = l == 1
        if not bad(J, c, root, l, cut):
            S = sum(bad(J + [e], c, root, l, cut) for e in E)
            bd = (j * p + (0 if one else (j + 1) * g)) if fw else (1 if one else j + 1) * g
            viol += S > bd
            mx[fw] = max(mx[fw], S / bd if bd else 0)
            seen[0] += 1
        else:
            viol += not all(bad(J + [e], c, root, l, cut) for e in E)
        # control: drop inner collisions
        if not bad(J, c, root, l, cut, False) and fw:
            neg += sum(bad(J + [e], c, root, l, cut, False) for e in E) > j * p + (j + 1) * g
        t0 = typ(J, c, root, l, cut, ds)
        ts = [typ(J + [e], c, root, l, cut, ds) for e in E]
        S = [t for t in ts if t != t0]
        bd = (k * p + (0 if one else j * g)) if fw else (1 if one else j + 1) * g
        viol += len(S) > bd
        mx[2 + fw] = max(mx[2 + fw], len(S) / bd)
        viol += len(set(S)) < len(S)
        viol += any(not t0 <= t for t in ts)
        if inI(t0, cut, ds):
            viol += any(inI(t, cut, ds) for t in S)
            seen[1] += 1
        else:
            seen[2] += any(inI(t, cut, ds) for t in S)
print(
    'blocks',
    n,
    'violations',
    viol,
    'max fill Bad inv,fwd; type inv,fwd',
    [round(v, 2) for v in mx],
    'seen notBad, J in I, entry to I',
    seen,
    'control (no inner clause) fails',
    neg,
)
