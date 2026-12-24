# schemes.py A B : tiny random schemes (seeds A..B-1, worlds enumerated directly); exact check of the steps of the
# total-calls bound
import random, itertools, math, sys
from collections import defaultdict


class Sch:
    def __init__(s, seed):
        R = s.R = random.Random(seed)
        s.memo = {}
        s.c = R.choice([4, 5, 5, 6])
        s.mu = []
        for x in range(s.c):
            k = R.choice([2, 2, 3]) if s.c > 4 else R.choice([2, 3, 4])
            w = [R.choice([1, 1, 1, 2, 5, 9]) for _ in range(k)]
            t = sum(w)
            s.mu.append([a / t for a in w])
        s.qG = R.choice([0, 1, 1, 2])
        s.qS = R.choice([1, 2, 2, 3])
        s.v = R.choice([1, 2, 2])
        s.q = s.qS + s.v
        s.gc = R.choice([1, 2])
        s.M = R.choice([2, 3, 4])
        s.sc = R.choice([1, 1, 2]) if s.M < 4 else 1
        s.mode = R.choice([0, 1, 2])
        s.drop = R.choice([0, 0, 0.25])
        s.hide = R.choice([0, 0.3, 0.6])
        s.rhos = [(m, r) for m in range(s.M) for r in range(s.sc)]
        s.acc = None
        s.acc = s.support()

    def rnd(s, key, f):
        if key not in s.memo:
            s.memo[key] = f()
        return s.memo[key]

    def gen(s, coin, rd):
        view = ()
        for _ in range(s.qG):
            x = s.rnd(('G', coin, view), lambda: s.R.randrange(s.c))
            view += ((x, rd(x)),)
        pk = s.rnd(('pk', tuple(y for x, y in view), coin if s.mode == 0 else 0), lambda: s.R.randrange(3))
        return (coin, view), pk

    def sign(s, sk, rho, rd):
        m, r = rho
        view = ()
        for j in range(s.qS):
            key = ('S', m, r, j, view[-1] if view else None, sk if s.mode == 0 else (sk[0] if s.mode == 1 else 0))
            x = s.rnd(key, lambda: s.R.randrange(s.c))
            view += ((x, rd(x)),)
        known = tuple(sorted(set(sk[1] + view)))

        def pick():
            return tuple(i for i in range(len(known)) if s.R.random() > s.hide)[: s.v + 1]

        idx = s.rnd(('sg', m, tuple(x for x, y in known)), pick)
        return view, tuple(known[i] for i in idx)

    def ver(s, pk, m, sg, rd):
        view = ()
        for j in range(s.v):

            def ch():
                if j < len(sg) and s.R.random() < 0.75:
                    return sg[j][0]
                return s.R.randrange(s.c)

            x = s.rnd(('V', pk, m, sg, view), ch)
            view += ((x, rd(x)),)
        key = (pk, m, sg, view)
        return view, (1 if s.acc is None else int(key in s.acc)), key

    def worlds(s):
        for f in itertools.product(*[range(len(a)) for a in s.mu]):
            p = math.prod(s.mu[x][f[x]] for x in range(s.c))
            for coin in range(s.gc):
                yield f, coin, p / s.gc

    def run(s, sk, pk, rho, rd):
        sv, sg = s.sign(sk, rho, rd)
        vv, A, key = s.ver(pk, rho[0], sg, rd)
        return (rho, sv, sg, vv, A), key

    def support(s):
        acc = set()
        for f, coin, p in s.worlds():
            sk, pk = s.gen(coin, f.__getitem__)
            for rho in s.rhos:
                acc.add(s.run(sk, pk, rho, f.__getitem__)[1])
        return {k for k in sorted(acc, key=repr) if s.R.random() >= s.drop}

    def hist(s, n):
        P = defaultdict(float)
        pr = len(s.rhos) ** -n
        for f, coin, p in s.worlds():
            sk, pk = s.gen(coin, f.__getitem__)
            rs = [s.run(sk, pk, rho, f.__getitem__)[0] for rho in s.rhos]
            for t in itertools.product(rs, repeat=n):
                P[(sk, pk, t)] += p * pr
        return P

    # H: frozenset of (x,y) -> dict from the verifier's cell set V of an accepted fresh run to its probability
    def fresh(s, sk, pk, H):
        key = ('fr', sk, H)
        if key in s.memo:
            return s.memo[key]
        d = dict(H)
        free = [x for x in range(s.c) if x not in d]
        out = defaultdict(float)
        for vals in itertools.product(*[range(len(s.mu[x])) for x in free]):
            g = dict(d)
            p = 1 / len(s.rhos)
            for x, y in zip(free, vals):
                g[x] = y
                p *= s.mu[x][y]
            for rho in s.rhos:
                r = s.run(sk, pk, rho, g.__getitem__)[0]
                if r[4]:
                    out[frozenset(x for x, y in r[3])] += p
        s.memo[key] = out
        return out

    def beta(s, sk, pk, H, Y):
        return sum(p for V, p in s.fresh(sk, pk, H).items() if not V & Y)


def cells(r):
    return {x for x, y in r[1] + r[3]}


def Vc(r):
    return {x for x, y in r[3]}


def Kof(h, ctl=0):
    sk, pk, t = h
    D0 = {x for x, y in sk[1]}
    cnt = defaultdict(int)
    val = dict(sk[1])
    for r in t:
        for x in cells(r):
            cnt[x] += 1
        val.update(r[1] + r[3])
    C = D0 | {x for x in cnt if cnt[x] >= 2}
    S = set().union(*[Vc(r) for r in t])
    return (sk, frozenset((x, val[x]) for x in C), frozenset(C & S) if not ctl else None), C, S, cnt, val, D0


def toks(h):
    for i, r in enumerate(h[2]):
        yield i, ('r', r[0])
        for xy in r[1] + r[3]:
            yield i, xy


def analyse(s, n, G, ctl=0):
    P = s.hist(n)
    pre = defaultdict(float)
    info = {}
    for h, p in P.items():
        info[h] = Kof(h, ctl)
        K = info[h][0]
        past = ()
        pre[(K, past)] += p
        for i, tk in toks(h):
            past += (tk,)
            pre[(K, past)] += p
    pins = {}
    for h, p in P.items():
        K, C = info[h][:2]
        past = ()
        seen = set()
        B = [set() for _ in range(n)]
        for i, tk in toks(h):
            nx = past + (tk,)
            if tk[0] != 'r':
                x, y = tk
                if x not in C and x not in seen and pre[(K, nx)] / pre[(K, past)] > G * s.mu[x][y] * (1 + 1e-12):
                    B[i].add(x)
                seen.add(x)
            past = nx
        pins[h] = B
    return P, info, pins, pre


def check(seed, n, G):
    s = Sch(seed)
    P, info, pins, pre = analyse(s, n, G)
    res = {}
    # pinned cells: K function of (H^-i,T,T'); tail bound per pair
    worst = 0
    fun = True
    ctlT = False
    ctlU = 0
    for i in range(n):
        kf = {}
        kf2 = {}
        a = defaultdict(float)
        b = defaultdict(float)
        u = defaultdict(float)
        for h, p in P.items():
            K, C, S, cnt, val, D0 = info[h]
            t = h[2]
            Hm = (h[0], t[:i] + t[i + 1 :])
            oth = D0.union(*[cells(r) for r in Hm[1]])
            oV = set().union(*[Vc(r) for r in Hm[1]])
            T = frozenset(x for x in cells(t[i]) - D0 if cnt[x] == 2)
            T2 = frozenset((C & Vc(t[i])) - oV)
            assert T <= oth and T2 <= oth and cells(t[i]) - oth == cells(t[i]) - C
            if kf.setdefault((Hm, T, T2), K) != K:
                fun = False
            if kf2.setdefault((Hm, T), K) != K:
                ctlT = True
            b[Hm] += p
            for k in range(1, len(pins[h][i]) + 1):
                a[(Hm, T, T2, k)] += p
                u[(Hm, k)] += p
        for (Hm, T, T2, k), p in a.items():
            worst = max(worst, p / b[Hm] / (math.comb(s.q, k) * G**-k))
        for (Hm, k), p in u.items():
            ctlU = max(ctlU, p / b[Hm] / (math.comb(s.q, k) * G**-k))
    res['fun'] = fun
    res['tail'] = worst
    res['ctlT'] = ctlT
    res['ctlU'] = ctlU
    EB = [sum(p * len(pins[h][i]) for h, p in P.items()) for i in range(n)]
    EC = sum(p * len(info[h][1]) for h, p in P.items())
    res['EB'] = sum(EB)
    d = s.qG + s.q * n
    g1 = math.log(G / s.q)
    res['pinbound'] = max(EB) / ((3 * math.log(d) * EC / n + 3) / g1) if g1 > 0 else None
    # code inequality: E X<=1 for several theta; c=1/2, and c=1 when perfectly complete; controls
    EX = {}
    for th in (None, 1, 0.5, 0.2):
        ex = ex1 = c1 = c2 = lhs = rhs = 0
        for h, p in P.items():
            sk, pk, t = h
            K, C, S, cnt, val, D0 = info[h]
            B = set().union(*pins[h])
            Y = (C - S) | B
            chi = {x: 1 for x in D0}
            D = set(D0)
            H = frozenset(sk[1])
            So = set()
            pb = 1
            lb = 0
            for i, r in enumerate(t):
                So |= Vc(r) & D
                if r[4]:
                    be = s.beta(sk, pk, H, Y & D)
                    assert be > 0
                    pb /= be
                    lb -= math.log(be)
                for x in cells(r) - D:
                    chi[x] = 1 if th is None else min(1, th * n / (i + 1))
                D |= cells(r)
                H |= frozenset(r[1] + r[3])
            assert So <= C & S and not So & Y
            PiS = math.prod(chi[x] / (1 + chi[x]) for x in So)
            PiY = math.prod(1 / (1 + chi[x]) for x in Y)
            allA = all(r[4] for r in t)
            ex += p * PiS * PiY * pb / 2**n
            ex1 += p * PiS * PiY * pb * allA
            c1 += p * PiS * math.prod(1 / (1 + chi[x]) for x in C - S) * pb * allA  # control: B not paid
            c2 += p * PiY * pb * allA  # control: shown cells not paid
            lhs += p * lb / n
            rhs += p * (
                math.log(2) + (sum(-math.log(chi[x]) for x in So) + sum(math.log(1 + chi[x]) for x in C | B)) / n
            )
        EX[th] = (ex, ex1, c1, c2, lhs - rhs)
    res['EX'] = [max(EX[t][j] for t in EX) for j in range(5)]
    return res


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: schemes.py FIRST END')
    a, b = int(sys.argv[1]), int(sys.argv[2])
    W = defaultdict(float)
    cnt = defaultdict(int)
    for seed in range(a, b):
        for n, G in ((2, 1.2), (2, 6.0), (3, 1.5), (3, 6.0)):
            r = check(seed, n, G)
            cnt['cases'] += 1
            cnt['notfun'] += not r['fun']
            cnt['ctlT'] += r['ctlT']
            cnt['ctlU'] += r['ctlU'] > 1 + 1e-9
            cnt['pins'] += r['EB'] > 1e-12
            W['tail'] = max(W['tail'], r['tail'])
            W['EB'] = max(W['EB'], r['EB'])
            if r['pinbound'] is not None:
                W['pinbound'] = max(W['pinbound'], r['pinbound'])
                cnt['pins, bound live'] += r['EB'] > 1e-12
            for j, k in enumerate(('EX', 'EX1', 'c1', 'c2')):
                W[k] = max(W[k], r['EX'][j])
                cnt[k + '>1'] += r['EX'][j] > 1 + 1e-9
            cnt['violations'] += r['EX'][4] > 1e-9
    print(dict(W), dict(cnt))
    assert cnt['cases']
    assert max(W[k] for k in ('tail', 'pinbound', 'EX', 'EX1')) <= 1 + 1e-9 and cnt['notfun'] == cnt['violations'] == 0
