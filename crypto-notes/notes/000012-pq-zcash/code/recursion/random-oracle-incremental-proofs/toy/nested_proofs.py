# nested proofs: every message is reassembled from the children; tampered records are rejected; argument: configuration
# 0 or 1
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from circuits import *
import random, sys, collections

GA = [(1, 2), (3, 2), (4, 1)]
OUT = [1, 2]
cfg, per = [((1, 5, 2, 4, 4, 4), (10, 3, 2, 1, 1)), ((2, 4, 4, 8, 8, 8), (4, 2, 1, 1))][int(sys.argv[1])]
P = Par(*cfg, GA, OUT)
lam, l = P.lam, P.l
random.seed(5)
kinds = collections.Counter()
mx = collections.Counter()
tam = [0, 0]


def kind(q, m):
    return (
        'line' if q.line else 'point',
        'd0' if q.dl == 0 else 'd1' if q.dl == 1 else 'd+',
        'b<=' if q.b <= m - lam else 'b>',
        'b0' if q.b == 0 else 'b+',
    )


def rec(j, p, c, q, depth):
    m = j * lam
    if j == 0:
        return
    log = []
    ok, r = prove_native(P, j, p, c, q, log)
    assert ok and verify(P, j, p, c, q, r)
    mx[j] = max(mx[j], len(log))
    mx['d'] = max([mx['d']] + [u.dl for u in log])
    if q:  # tamper y, c', one message
        for _ in range(3):
            c2, y, ms = r
            w = random.randrange(3)
            if w == 0:
                y = list(y)
                y[random.randrange(len(y))] ^= random.randrange(1, 65536)
            elif w == 1:
                c2 = list(c2)
                c2[random.randrange(3)] ^= 1
            else:
                i = random.randrange(len(ms))
                u = list(ms[i])
                u[random.randrange(len(u))] ^= random.randrange(1, 65536)
                ms = ms[:i] + (tuple(u),) + ms[i + 1 :]
            tam[0] += 1
            tam[1] += verify(P, j, p, c, q, (c2, y, ms))
    by = collections.defaultdict(list)
    for u, msg in zip(log, r[2]):
        ch = split(P, u, m)
        cc = c
        ys = []
        for d in range(P.L):
            cc, y = answer(P, m - lam, [d >> i & 1 for i in range(lam)] + p, cc, ch)
            ys.append(y)
        assert tuple(assemble(P, u, m, ys)) == msg and tuple(cc) == r[0]
        kinds[(depth,) + kind(u, m)] += 1
        by[kind(u, m)].append(u)
    pick = [max(v, key=lambda u: u.dl) for v in by.values()] if depth < 2 else []
    pick += random.sample(log, per[depth])
    tr = P.run(c, 1 << m)
    for u in pick:
        d = random.randrange(P.L)
        rec(j - 1, [d >> i & 1 for i in range(lam)] + p, tr[d << (m - lam)], split(P, u, m), depth + 1)


c = [7, 1234, 999]
rec(l, [], c, None, 0)
# a point query with 0<b (never produced by the protocol) for completeness of the split into children
log = []
prove_native(P, l, [], c, None, log)
u = max(log, key=lambda u: u.dl)
for b in (1, l * lam - lam, l * lam - lam + 1, l * lam):
    q = Q(u.C, u.dl, b, False, [(random.randrange(65536), random.randrange(65536)) for _ in range(l * lam)])
    ok, r = prove_native(P, l, [], c, q)
    assert ok
    ch = split(P, q, l * lam)
    cc = c
    ys = []
    for d in range(P.L):
        cc, y = answer(P, l * lam - lam, [d >> i & 1 for i in range(lam)], cc, ch)
        ys.append(y)
    assert tuple(assemble(P, q, l * lam, ys)) == r[1]
print(cfg, 'ok; max msgs per level, depth', dict(mx), 'tampered/accepted', tam)
print(sorted(kinds.items()))
