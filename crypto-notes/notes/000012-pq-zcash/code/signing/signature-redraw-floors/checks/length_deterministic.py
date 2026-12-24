# deterministic-query verifier: split into pieces, hit rate, and the two inequalities of the one-signature forger
from schemes import *


class DQ(Sch):
    def ver(s, pk, m, sg, rd):
        def ch():
            c = [x for x, y in sg if s.R.random() < 0.8] + [s.R.randrange(s.c)]
            return tuple(sorted(set(c)))[:3]

        view = tuple((x, rd(x)) for x in s.rnd(('V', pk, m, sg), ch))
        key = (pk, m, sg, view)
        return view, (1 if s.acc is None else int(key in s.acc)), key


def pieces(s, A, G):
    R = set(A)
    out = {}
    mu = lambda a: math.prod(s.mu[x][y] for x, y in a)
    pcs = []
    while R:
        Z = sum(map(mu, R))
        mg = defaultdict(float)
        for a in R:
            for k in range(1, len(a) + 1):
                for I in itertools.combinations(a, k):
                    mg[I] += mu(a) / Z
        hv = [I for I in mg if mg[I] > G ** len(I) * mu(I) * (1 + 1e-12)]
        I = max(hv, key=len) if hv else ()
        pc = {a for a in R if set(I) <= set(a)}
        R -= pc
        pcs.append((I, pc))
        for a in pc:
            out[a] = frozenset(x for x, y in I)
    return out, pcs, mu


def chk(seed, G):
    s = DQ(seed)
    s.v = 3
    by = defaultdict(list)
    for pk, m, sg, v in s.acc:
        by[(pk, m, sg)].append(v)
    Iof = {}
    wa = wb = 0
    R = random.Random(seed)
    for k, A in by.items():
        o, pcs, mu = pieces(s, A, G)
        for a in o:
            Iof[k + (a,)] = o[a]
        for i in (1, 2, 3):
            wa = max(wa, sum(mu(a) for a in o if len(o[a]) >= i) * G**i)
        I, pc = pcs[R.randrange(len(pcs))]
        rest = [x for x, y in A[0] if x not in dict(I)]
        M = int(3 * len(A[0]) * G) + 1
        miss = 0
        for _ in range(60):
            Ls = {x: set(R.choices(range(len(s.mu[x])), s.mu[x], k=M)) for x in rest}
            miss += not any(all(y in Ls[x] for x, y in a if x in Ls) for a in pc)
        wb = max(wb, miss / 60 / (len(A[0]) * G / M))
    P = s.hist(1)
    pre = defaultdict(float)
    tk = lambda sk: [('r', sk[0])] + list(sk[1])
    fr = defaultdict(lambda: defaultdict(float))
    p0 = defaultdict(float)
    for (sk, pk, (r,)), p in P.items():
        K = (pk, r[0][0], r[2], r[3])
        past = ()
        pre[(K, past)] += p
        p0[sk] += p
        for a in tk(sk):
            past += (a,)
            pre[(K, past)] += p
        if r[4]:
            fr[sk][Iof[K]] += p
    z = min(G / 2, G / max(s.qG, 1))
    e1 = e2 = c2 = nb = 0
    for (sk, pk, (r,)), p in P.items():
        if not r[4]:
            continue
        K = (pk, r[0][0], r[2], r[3])
        past = ()
        seen = Vc(r).copy()
        B = set()
        for a in tk(sk):
            nx = past + (a,)
            if a[0] != 'r':
                if a[0] not in seen and pre[(K, nx)] / pre[(K, past)] > G * s.mu[a[0]][a[1]] * (1 + 1e-12):
                    B.add(a[0])
                seen.add(a[0])
            past = nx
        I = Iof[K]
        be = sum(w for J, w in fr[sk].items() if not J & B) / p0[sk]
        nb += bool(B)
        e1 += p * z ** (len(I) + len(B))
        e2 += p * 2.0 ** -(len(I) + len(B)) / be
        c2 += p / be
    return wa, wb, e1 / (len({(k[0], k[2]) for k in s.acc}) * 2 * math.e), e2, c2, nb > 0, e1


o = [chk(sd, G) for sd in range(150) for G in (1.3, 2.2, 4)]
print(
    len(o),
    'pins',
    sum(a[5] for a in o),
    'piece mass',
    max(a[0] for a in o),
    'miss rate',
    max(a[1] for a in o),
    'budget',
    max(a[2] for a in o),
    'X',
    max(a[3] for a in o),
    'ctl>1',
    sum(a[4] > 1 + 1e-9 for a in o),
)
assert all(max(a[:4]) <= 1 + 1e-9 for a in o)
