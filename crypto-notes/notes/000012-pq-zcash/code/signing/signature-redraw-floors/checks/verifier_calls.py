# verifier-call bound: ranks, single code, E X <= 1 per block (weights alpha_i), beta_i <= beta*_i
from schemes import *


def chk(seed, N, lo):
    s = Sch(seed)
    P = s.hist(N)
    out = [0, 0, 0]
    for tn in (0.5, 1, 3):
        ex = c = 0
        zmax = s.qG + s.q * N
        od = lambda z: min(1, tn / z)
        for (sk, pk, t), p in P.items():
            order = []
            for x, y in sk[1]:
                if x not in order:
                    order.append(x)
            D = set(order)
            S = set()
            H = frozenset(sk[1])
            st = []
            code = set()
            SN = set().union(*[Vc(r) for r in t])
            for i, r in enumerate(t):
                U = D - S
                st.append((H, set(U), set(D)))
                if i >= lo and r[4]:
                    code |= {order.index(x) + 1 for x in Vc(r) & U}
                for x, y in r[1] + r[3]:
                    if x not in D and x not in Vc(r) and x not in order:
                        order.append(x)
                D |= cells(r)
                S |= Vc(r)
                H |= frozenset(r[1] + r[3])
            Pi = math.prod((od(z) if z in code else 1) / (1 + od(z)) for z in range(1, min(zmax, s.c) + 1))
            x = 1
            for i in range(lo, N):
                if t[i][4]:
                    H, U, D = st[i]
                    b = s.beta(sk, pk, H, {a for a in U if order.index(a) + 1 not in code})
                    bs = s.beta(sk, pk, H, D - SN)
                    out[2] += b > bs + 1e-12
                    x *= s.beta(sk, pk, H, set()) / b
            ex += p * Pi * x
            c += p * x
        out[0] = max(out[0], ex)
        out[1] = max(out[1], c)
    return out


o = [chk(sd, N, lo) for sd in range(40) for N, lo in ((2, 1), (3, 1))]
print(
    len(o), 'EX', max(a[0] for a in o), 'control>1', sum(a[1] > 1 + 1e-9 for a in o), 'beta>beta*', sum(a[2] for a in o)
)
assert all(a[0] <= 1 + 1e-9 and a[2] == 0 for a in o)
