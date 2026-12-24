# pinned cells, per-step form: Pr[pair=(T,T'), this step pinned | H^-i, run's past] <= 2^-gamma; control: no pair
from schemes import *
import schemes


# pointer scheme: run m reads a private cell whose value names a shared cell, so the union over pairs is needed
class Ptr(Sch):
    def __init__(s, par):
        M, k, show = par
        s.R = random.Random(1)
        s.memo = {}
        s.M = M
        s.k = k
        s.show = show
        s.c = M + k
        s.mu = [[1 / k] * k] * M + [[1.0]] * k
        s.qG = 0
        s.qS = 2
        s.v = 1
        s.q = 2
        s.gc = 1
        s.sc = 1
        s.drop = 0
        s.rhos = [(m, 0) for m in range(M)]
        s.acc = None
        s.acc = s.support()

    def gen(s, coin, rd):
        return (0, ()), 0

    def sign(s, sk, rho, rd):
        y = rd(rho[0])
        return ((rho[0], y), (s.M + y, 0)), y

    def ver(s, pk, m, sg, rd):
        x = m if s.show == 0 else s.M + sg
        v = ((x, rd(x)),)
        return v, int(s.show or v[0][1] == sg), (m, sg, v)


def step(s, n, G):
    P, info, pins, pre = analyse(s, n, G)
    w = c = fa = 0
    for i in range(n):
        a = defaultdict(float)
        u = defaultdict(float)
        b = defaultdict(float)
        e = defaultdict(float)
        for h, p in P.items():
            K, C, S, cnt, val, D0 = info[h]
            t = h[2]
            Hm = (h[0], t[:i] + t[i + 1 :])
            oV = set().union(*[Vc(r) for r in Hm[1]])
            T = frozenset(x for x in cells(t[i]) - D0 if cnt[x] == 2)
            T2 = frozenset((C & Vc(t[i])) - oV)
            past = (t[i][0],)
            seen = set()
            for x, y in t[i][1] + t[i][3]:
                if x not in C and x not in seen:
                    b[(Hm, past)] += p
                    e[(Hm, past, x, y)] += p
                    if x in pins[h][i]:
                        a[(Hm, past, T, T2)] += p
                        u[(Hm, past)] += p
                seen.add(x)
                past += ((x, y),)
        for k, p in a.items():
            w = max(w, p / b[k[:2]] * G)
        for k, p in u.items():
            c = max(c, p / b[k] * G)
        for k, p in e.items():
            fa = max(fa, abs(p / b[k[:2]] - s.mu[k[2]][k[3]]))
    return w, c, fa


pt = [step(Ptr((4, 5, 0)), 3, 4.9), step(Ptr((4, 4, 1)), 4, 3.9)]
print('ptr', *pt, flush=True)
assert all(a[0] <= 1 + 1e-9 and a[2] < 1e-9 for a in pt)
o = [step(Sch(sd), n, G) for sd in range(40) for n, G in ((2, 1.3), (2, 2.5), (3, 1.8))]
print(
    'random',
    len(o),
    'max',
    max(a[0] for a in o),
    'control>1',
    sum(a[1] > 1 + 1e-9 for a in o),
    'max',
    max(a[1] for a in o),
    'fresh-run error',
    max(a[2] for a in o),
)
assert all(a[0] <= 1 + 1e-9 and a[2] < 1e-9 for a in o)
schemes.Sch = Ptr
for par in ((4, 5, 0), (4, 5, 1)):
    for n, G in ((3, 4.9), (4, 4.9), (4, 2.4)):
        r = schemes.check(par, n, G)
        print(
            par,
            n,
            G,
            {k: r[k] for k in ('fun', 'tail', 'ctlU', 'EB', 'pinbound')},
            [round(x, 3) for x in r['EX']],
            flush=True,
        )
        assert r['fun'] and max(r['tail'], r['pinbound'], *r['EX'][:2]) <= 1 + 1e-9 and r['EX'][4] <= 1e-9
