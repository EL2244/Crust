#!/usr/bin/env python3
# Checks the bound for parallel calls as exact norms. Wide-state limit: cells are independent, a shared edge is a fixed
# edge; values are lumped (empty, void +-, one named inner part of weight g, one named cut of weight p; void never
# links). m named inner parts stand for tau, md named cuts for t. usage: wide_layers.py seed runs w [m]
import numpy as np, random, itertools, sys

seed = int(sys.argv[1])
random.seed(seed)
np.random.seed(seed)
mx = {}
viol = 0
ctl = 0
runs = 0


def rec(k, v, b):
    global viol
    mx[k] = max(mx.get(k, 0), v / b)
    viol += v > b * (1 + 1e-9)


def paths(E, l):
    out = []
    fr = [((), 0)]
    for _ in range(l):
        nf = [(p + (i,), e[1]) for p, n in fr if n >= 0 for i, e in E if e[0] == n]
        out += nf
        fr = nf
    return out


for it in range(int(sys.argv[2])):
    w = int(sys.argv[3])
    m, md = (int(sys.argv[4]), 1) if len(sys.argv) > 4 else (random.randint(1, 3), random.randint(1, 2))
    k = random.randint(1, md)
    l = random.randint(1, 4)
    p, g = random.choice(((1e-7, 1e-12), (1e-12, 4e-8), (4e-8, 4e-8)))
    # fixed edges: (start, end, cut), -1 void
    J = [
        (100 + i, (random.randrange(m), random.randrange(-1, m), random.randrange(-1, md)))
        for i in range(random.randint(0, 1 if len(sys.argv) > 4 else 3))
    ]
    pr = random.choice((1, 0.7, 0.4))
    cells = []
    Op = []
    Od = []
    for j in range(w):
        if random.random() < pr:
            a = random.randrange(m) if random.random() < 0.6 else 0
            V = [(a, -1, -1)] * 2 + [(a, c, -1) for c in range(m)] + [(a, -1, d) for d in range(md)]
            wt = [g] * m + [p] * md
            row = 1
        else:
            b, e = random.randrange(-1, m), random.randrange(-1, md)
            V = [(-2, b, e)] * 2 + [(c, b, e) for c in range(m)]
            wt = [g] * m
            row = 0
        sg = np.array([random.choice((1, -1)) for _ in wt]) if random.random() < 0.5 else np.ones(len(wt))
        wt = np.array(wt)
        s0 = (sg * wt).sum()
        v = 1 - wt.sum()
        W = np.r_[(v - s0) / 2, (v + s0) / 2, wt]
        S = np.r_[0, 1, -1, sg]
        psi = np.r_[1, -np.sqrt(W)]
        K = np.eye(len(psi)) - np.outer(psi, psi)
        Op.append(K @ np.diag(S) @ K)
        Od.append(S)
        cells.append([None] + V)
    sh = [len(c) for c in cells]
    n = int(np.prod(sh))
    bad = np.zeros(n, bool)
    two = bad.copy()
    I = bad.copy()
    S = np.zeros((w, n), bool)
    for z, cf in enumerate(itertools.product(*cells)):
        E = J + [(j, e) for j, e in enumerate(cf) if e]
        d = dict(E)
        P = paths(E, l)
        a = [d[q[-1]][2] if d[q[-1]][2] >= 0 else (q[-1],) for q, _ in P]
        b = [0] + [e if e >= 0 else (q[-1],) for q, e in P if len(q) < l]
        bad[z] = len(set(a)) < len(a) or len(set(b)) < len(b)
        T = [(q, c) for (q, _), c in zip(P, a) if type(c) is int and c < k]
        cs = [c for _, c in T]
        two[z] = len(set(cs)) < len(cs)
        I[z] = sorted(cs) == list(range(k))
        for q, _ in T:
            for i in q:
                if i < 100:
                    S[i, z] = True
    ap = lambda j, v: np.moveaxis(np.tensordot(Op[j], v.reshape(sh), (1, j)), 0, j).ravel()
    dg = [np.moveaxis(np.broadcast_to(Od[j], sh[:j] + sh[j + 1 :] + [sh[j]]), -1, j).ravel() for j in range(w)]

    def O(v, o):
        for j in o:
            v = ap(j, v)
        return v

    def A(v, o):
        for j in o:
            v = ~S[j] * ap(j, ~S[j] * v) + S[j] * dg[j] * v
        return v

    fw, bw = list(range(w)), list(range(w))[::-1]

    def nrm(L, R, pin):
        v = np.random.randn(n) * R
        s = 0
        for _ in range(120):
            q = np.linalg.norm(v)
            if q < 1e-300:
                return 0.0
            v = v / q
            u = L * (O(v, fw) - (A(v, fw) if pin else 0))
            s = np.linalg.norm(u)
            v = R * (O(u, bw) - (A(u, bw) if pin else 0))
        return s

    mc = 1 if l == 1 else m
    r1 = (3 * (md * p + mc * g)) ** 0.5
    r2 = (3 * (k * p + mc * g)) ** 0.5
    assert w * r1 < 0.007
    cp = (w * l * mc * g) ** 0.5
    fb = nrm(bad, ~bad, 0)
    ft = nrm(two, ~two, 0)
    rec('Bad', fb, w**0.5 * 2.47 * (md * p + mc * g) ** 0.5 + 3.52 * cp)
    rec('Two', ft, ((2 * w) ** 0.5 * r2 + 2.007 * 3**0.5 * cp) / 0.993)
    ctl += fb > 1.01 * (w**0.5 * r1 + 12**0.5 * cp)
    mx['Bad/(w r)'] = max(mx.get('Bad/(w r)', 0), fb / w / r1)
    if l == 1:
        rec('Bad l=1', fb, 2.47 * (w * (md * p + g)) ** 0.5)
    if I.any():
        x = nrm(np.ones(n, bool), I, 1)
        y = nrm(I, ~I, 0)
        z = nrm(I, I, 1)
        fi = 3.1 * (w * k * p) ** 0.5 + 2.53 * (k + 2) ** 0.5 * cp
        rec('(O-O0)I', x, fi)
        rec('IO(1-I)', y, fi)
        rec('I(O-O0)I', z, 2 / 3 * w * r2 * r2 + w * r2 * fi)
        if l == 1:
            rec('(O-O0)I l=1', x, 3.1 * (w * k * (p + g)) ** 0.5)
    runs += 1
print(
    'w',
    sys.argv[3],
    'seed',
    seed,
    'runs',
    runs,
    'violations',
    viol,
    {k: round(float(v), 2) for k, v in mx.items()},
    'control (one leaf for two) fails',
    ctl,
)
