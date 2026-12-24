# length_adaptive.py A B : length bound for adaptive verifiers: pin moments and E X <= 1, exact, with controls
from schemes import *


def chk(seed, n, Gm):
    s = Sch(seed)
    R = random.Random(seed)
    W = list(s.worlds())
    nr = len(s.rhos)
    strs = sorted({k[2] for k in s.acc}, key=repr)[:40] + [None]
    um = {}
    u = lambda G, t: um.setdefault(
        (G, t),
        R.choice([0.02, 0.3, 1, 1, 8])
        * (30 if all(a[1] is None or (t0, a[0], a[1], a[2]) in s.acc for a in t for t0 in [pkof[G]]) else 1),
    )
    rec = lambda r: (r[0][0], r[2], r[3]) if r[4] else (r[0][0], None, ())
    pkof = {}
    for f, coin, p in W:
        a_, b0 = s.gen(coin, f.__getitem__)
        pkof[a_] = b0
    P = defaultdict(float)
    Pu = defaultdict(float)
    full = defaultdict(float)
    if len({k[2] for k in s.acc}) > 40 or len(strs) ** n * len(W) * s.M**n > 3e6:
        return None
    for f, coin, p in W:
        sk, pk = s.gen(coin, f.__getitem__)
        rs = [s.run(sk, pk, rho, f.__getitem__)[0] for rho in s.rhos]
        vr = {
            (m, g): ((m, g, s.ver(pk, m, g, f.__getitem__)[0]) if g is not None else (m, None, ()))
            for m in range(s.M)
            for g in strs
        }
        for t in itertools.product(rs, repeat=n):
            for r0 in rs:
                P[(sk, pk, r0, tuple(map(rec, t)))] += p / nr ** (n + 1)
                full[(sk, pk, r0, t)] += p / nr ** (n + 1)
        for ms in itertools.product(range(s.M), repeat=n):
            ts = [tuple(vr[(m, g)] for m, g in zip(ms, gs)) for gs in itertools.product(strs, repeat=n)]
            w = [u(sk, t) for t in ts]
            Z = sum(w)
            for t, a in zip(ts, w):
                for r0 in rs:
                    Pu[(sk, pk, r0, t)] += p / nr / s.M**n * a / Z
    pre = defaultdict(float)
    tk = lambda r: [('r', r[0])] + list(r[1] + r[3])
    for (sk, pk, r0, t), p in P.items():
        past = ()
        pre[(sk, t, past)] += p
        for a in tk(r0):
            past += (a,)
            pre[(sk, t, past)] += p
    B = {}
    for key in P:
        sk, pk, r0, t = key
        seen = {x for x, y in sk[1]} | {x for a in t for x, y in a[2]}
        past = ()
        b = set()
        for a in tk(r0):
            nx = past + (a,)
            if a[0] != 'r':
                if a[0] not in seen and pre[(sk, t, nx)] / pre[(sk, t, past)] > Gm * s.mu[a[0]][a[1]] * (1 + 1e-12):
                    b.add(a[0])
                seen.add(a[0])
            past = nx
        B[key] = b
    Sz = lambda t: {x for a in t for x, y in a[2]}
    # sharpest one-pin form: P_u-mass of {|B|>=1} weighted by the colouring, against q/G
    o = [0, 0, 0, 0]
    for rho in (0.9, 0.5, 0.25):
        for z in (1, Gm, 5 * Gm, 50 * Gm):
            bd = (1 + z / Gm) ** s.q
            o[0] = max(o[0], sum(Pu[k] * (z * rho) ** len(B[k]) * (1 - rho) ** len(Sz(k[3])) for k in P) / bd)
    # per-step form with the red set {x}: P_u[step pinned | G, past] <= 2^-gamma; control: P for P_u
    a = defaultdict(float)
    c_ = defaultdict(float)
    b_ = defaultdict(float)
    for k, p in P.items():
        past = (k[2][0],)
        seen = set()
        for x, y in k[2][1] + k[2][3]:
            b_[(k[0], past)] += p
            if x in B[k] and x not in seen:
                a[(k[0], past)] += Pu[k]
                c_[(k[0], past)] += p
            seen.add(x)
            past += ((x, y),)
    o[0] = max([o[0]] + [p / b_[k] * Gm for k, p in a.items()])
    o[1] = max([0] + [p / b_[k] * Gm for k, p in c_.items()])
    for th in (1, 0.3, 3):
        ex = c = 0
        for (sk, pk, r0, t), p in full.items():
            tau = tuple(map(rec, t))
            b = B[(sk, pk, r0, tau)]
            S = Sz(tau)
            G = {x for x, y in sk[1]}
            F = G | cells(r0)
            H = frozenset(sk[1] + r0[1] + r0[3])
            x = 1
            for r in t:
                Dp = {a for a, y in H} - F
                if r[4] and not Vc(r) & Dp:
                    x /= s.beta(sk, pk, H, (G - S) | b | Dp)
                else:
                    x = 0
                H |= frozenset(r[1] + r[3])
            ex += p * x * 2.0 ** -len(G) * (1 + 1 / th) ** -len(b) * (1 + th) ** -len(S & (F - G))
            c += p * x * (1 + 1 / th) ** -len(b)
        o[2] = max(o[2], ex)
        o[3] = max(o[3], c)
    return o, any(B.values())


if len(sys.argv) != 3:
    sys.exit('usage: length_adaptive.py FIRST END')
w = [0] * 4
n_ = p_ = 0
c1 = c3 = 0
for sd in range(int(sys.argv[1]), int(sys.argv[2])):
    for n, Gm in ((1, 1.5), (1, 8), (2, 2.5)):
        r = chk(sd, n, Gm)
        if r:
            n_ += 1
            p_ += r[1]
            w = [max(a, b) for a, b in zip(w, r[0])]
            c1 += r[0][1] > 1 + 1e-9
            c3 += r[0][3] > 1 + 1e-9
print('cases', n_, 'with pins', p_, 'pin moment', w[0], 'ctl', w[1], c1, 'X', w[2], 'ctl', w[3], c3)
assert n_ and max(w[0], w[2]) <= 1 + 1e-9
