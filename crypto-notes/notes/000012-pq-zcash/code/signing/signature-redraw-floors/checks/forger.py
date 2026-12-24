# forger.py A B : the planting step and one try of Section 5, on the toy schemes of schemes.py (seeds A..B-1)
# ctl 0 follows the proof; the controls should fail: ctl 1 ignores the pinned cells, ctl 2 leaves the shown part of the
# core out of K
import random, sys, math
from collections import defaultdict
from schemes import *


def draw(R, d):
    t = R.random() * sum(d.values())
    for k, w in d.items():
        t -= w
        if t <= 0:
            return k
    return k


def sim(seed, n, G, trials, ctl):
    s = Sch(seed)
    P, info, pins, pre = analyse(s, n, G, ctl == 2)
    R = random.Random(seed * 7 + 1)
    rec = lambda h: (h[1], tuple((r[0][0], r[2], r[3]) for r in h[2]))
    post = defaultdict(dict)
    kids = defaultdict(dict)
    leaf = {}
    for h, p in P.items():
        post[rec(h)][h] = p
        K = info[h][0]
        past = ()
        for i, tk in toks(h):
            kids[(K, past)][tk] = pre[(K, past + (tk,))]
            past += (tk,)
        leaf[(K, past)] = h
    smp = lambda x: draw(R, dict(enumerate(s.mu[x])))
    bad = hit = tries = calls = dis = 0
    eb = 0
    law = defaultdict(int)
    for _ in range(trials):
        f = [smp(x) for x in range(s.c)]
        sk, pk = s.gen(R.randrange(s.gc), f.__getitem__)
        t = tuple(s.run(sk, pk, R.choice(s.rhos), f.__getitem__)[0] for _ in range(n))
        h1 = draw(R, post[rec((sk, pk, t))])
        K, C = info[h1][:2]
        past = ()
        seen = set()
        B = set()
        while (K, past) in kids:
            d = kids[(K, past)]
            tk = next(iter(d))
            if tk[0] == 'r' or tk[0] in C or tk[0] in seen:
                tk = draw(R, d)
            else:
                x = tk[0]
                Z = sum(d.values())
                pin = {k: w for k, w in d.items() if w / Z > G * s.mu[x][k[1]] * (1 + 1e-12)}
                if R.random() < sum(pin.values()) / Z:
                    tk = draw(R, pin)
                    B.add(x)
                else:
                    while 1:
                        y = smp(x)
                        f[x] = y
                        calls += 1
                        if (x, y) in d and (x, y) not in pin and R.random() < d[(x, y)] / Z / s.mu[x][y] / G:
                            tk = (x, y)
                            break
            if tk[0] != 'r':
                seen.add(tk[0])
            past += (tk,)
        h = leaf[(K, past)]
        assert h[1] == pk and B == set().union(*pins[h])
        K, C, S, cnt, val, D0 = info[h]
        Y = (C - S) | (B if ctl != 1 else set())
        law[(len(C), len(B), len(S))] += 1
        dis += any(f[x] != val[x] for x in val if x not in Y)
        i = R.randrange(n)
        H = dict(h[0][1])
        for r in h[2][:i]:
            H.update(r[1] + r[3])
        eb += s.beta(h[0], pk, frozenset(H.items()), Y & set(H))
        new = {}

        def rd(x):
            if x in H:
                return H[x]
            if x not in new:
                new[x] = f[x] = smp(x)
            return new[x]

        r = s.run(h[0], pk, R.choice(s.rhos), rd)[0]
        tries += 1
        if r[4] and not Vc(r) & Y & set(H):
            hit += 1
            bad += not s.ver(pk, r[0][0], r[2], f.__getitem__)[1]
    ex = defaultdict(float)
    for h, p in P.items():
        ex[(len(info[h][1]), len(set().union(*pins[h])), len(info[h][2]))] += p
    tv = sum(abs(ex[k] - law[k] / trials) for k in set(ex) | set(law)) / 2
    return bad, dis, hit / tries - eb / tries, calls / trials / (n * s.q * G), tv


if len(sys.argv) != 3:
    sys.exit('usage: forger.py FIRST END')
for ctl in (0, 1, 2):
    o = [sim(sd, n, G, 4000, ctl) for sd in range(int(sys.argv[1]), int(sys.argv[2])) for n, G in ((2, 1.3), (3, 2.0))]
    print(
        'ctl',
        ctl,
        'cases',
        len(o),
        'rejects',
        sum(a[0] for a in o),
        'disagree',
        sum(a[1] for a in o),
        'max|hit-beta|',
        round(max(abs(a[2]) for a in o), 3),
        'calls/bound',
        round(max(a[3] for a in o), 3),
        'TV',
        round(max(a[4] for a in o), 3),
        flush=True,
    )
    assert ctl or not any(a[0] or a[1] for a in o)
