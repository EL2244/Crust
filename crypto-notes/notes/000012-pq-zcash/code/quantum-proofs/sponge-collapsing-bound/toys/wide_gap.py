#!/usr/bin/env python3
# the gap bound end to end where it is not void, same lumped wide-state limit as wide_layers.py. Start g + b (types tied
# to a label register, |b| = beta off I), random stage-2 programs, best verdict. usage: wide_gap.py seed draws
import numpy as np, random, itertools, sys

seed = int(sys.argv[1])
random.seed(seed)
rg = np.random.default_rng(seed)
mx = 0
mr = 0
viol = 0
runs = 0
ctl = 0


def paths(E, l):
    out = []
    fr = [((), 0)]
    for _ in range(l):
        nf = [(p + (i,), e[1]) for p, n in fr if n >= 0 for i, e in E if e[0] == n]
        out += nf
        fr = nf
    return out


for it in range(int(sys.argv[2])):
    w = random.randint(2, 4)
    m = random.randint(1, 3)
    k = random.randint(1, 2)
    l = random.randint(1, 3)
    p, g = random.choice(((1e-4, 1e-9), (1e-9, 1e-4), (1e-4, 1e-4), (1e-3, 1e-3)))
    t2 = random.randint(1, 6)
    J = [
        (100 + i, (random.randrange(m), random.randrange(-1, m), random.randrange(-1, k)))
        for i in range(random.randint(0, 2))
    ]
    cells = []
    Op = []
    for j in range(w):
        if random.random() < 0.65:
            a = random.randrange(m) if random.random() < 0.5 else 0
            V = [(a, -1, -1)] * 2 + [(a, c, -1) for c in range(m)] + [(a, -1, d) for d in range(k)]
            wt = [g] * m + [p] * k
        else:
            b, e = random.randrange(-1, m), random.randrange(-1, k)
            V = [(-2, b, e)] * 2 + [(c, b, e) for c in range(m)]
            wt = [g] * m
        sg = rg.choice([1, -1], len(wt))
        wt = np.array(wt)
        s0 = (sg * wt).sum()
        v = 1 - wt.sum()
        psi = np.r_[1, -np.sqrt(np.r_[(v - s0) / 2, (v + s0) / 2, wt])]
        K = np.eye(len(psi)) - np.outer(psi, psi)
        Op.append(K @ np.diag(np.r_[0, 1, -1, sg]) @ K)
        cells.append([None] + V)
    sh = [len(c) for c in cells]
    lab = []
    ids = {}
    for cf in itertools.product(*cells):
        E = J + [(j, e) for j, e in enumerate(cf) if e]
        d = dict(E)
        T = sorted((d[q[-1]][2], q) for q, _ in paths(E, l) if d[q[-1]][2] >= 0)
        lab.append(ids.setdefault(tuple(T), len(ids)) if [c for c, _ in T] == list(range(k)) else -1)
    lab = np.array(lab)
    nl = min(len(ids), 4)
    if nl < 2:
        continue
    use = random.sample(range(len(ids)), nl)
    n = len(lab)
    A = nl * w
    beta = random.choice((0, 0, 0.01, 0.05))
    r = (3 * (k * p + (1 if l == 1 else m) * g)) ** 0.5
    u = (t2 + 1) * r
    bd = beta**2 + 6 * beta * u + 3 * u * u
    few = np.array([sum(z > 0 for z in ix) for ix in np.ndindex(*sh)])
    for tr in range(6):
        for bad in (0, 1):  # bad = control: labels not tied to types
            ph = np.zeros((nl, A, n))
            hb = np.zeros((nl, A, n))
            cm = rg.normal(size=n) * (lab < 0) * 0.1**few
            for M in range(nl):
                on = lab == use[0 if bad else M]
                wt = on * (1e-3 ** (few - few[on].min()) if tr & 1 else 1)
                ph[M, M * w : (M + 1) * w] = (rg.normal(size=(w, 1)) if tr & 1 else rg.normal(size=(w, n))) * wt
                hb[M, M * w : (M + 1) * w] = rg.normal(size=(w, 1)) * cm
            ph = ph / np.linalg.norm(ph) * (1 - beta**2) ** 0.5 + (
                hb / np.linalg.norm(hb) * beta if beta and hb.any() else 0
            )
            for q in range(t2):
                U = (
                    np.linalg.qr(rg.normal(size=(A, A)))[0]
                    if tr > 1
                    else np.eye(A)[np.concatenate([M * w + rg.permutation(w) for M in range(nl)])]
                )
                ph = np.einsum('ab,mbn->man', U, ph)
                for a in range(A):
                    j = a % w
                    ph[:, a] = np.moveaxis(
                        np.tensordot(Op[j], ph[:, a].reshape([nl] + sh), (1, j + 1)), 0, j + 1
                    ).reshape(nl, n)
            s = ph.sum(0)
            D = s @ s.T - sum(x @ x.T for x in ph)
            ev = np.linalg.eigvalsh(D)
            gap = max(ev[ev > 0].sum(), -ev[ev < 0].sum())
            if bad:
                ctl += gap > bd
            else:
                mx = max(mx, gap / bd)
                mr = max(mr, gap / (u + beta))
                viol += gap > bd
                runs += 1
print(
    'seed',
    seed,
    'programs',
    runs,
    'violations',
    viol,
    'max gap/bound',
    round(mx, 3),
    'max gap/(u+beta)',
    round(mr, 4),
    'control (labels free of types) exceeds',
    ctl,
)
