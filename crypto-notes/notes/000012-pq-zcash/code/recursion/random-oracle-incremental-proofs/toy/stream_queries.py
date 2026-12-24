# every prover message equals the answer to its stream query (one pass); 'tight form' is del* with the measured number
# of maps for l^2; argument: configuration 0..3
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from circuits import *
import random, sys

GA = [(1, 2), (3, 2), (4, 1)]
OUT = [1, 2]
cfg = [(1, 5, 2, 4, 8, 8), (1, 6, 2, 4, 4, 4), (2, 4, 4, 8, 8, 8), (2, 5, 4, 8, 4, 4)][int(sys.argv[1])]
lam, l, ast, Del, k1, k2 = cfg
P = Par(*cfg, GA, OUT)
m = l * lam
shapes = []
for seed in (1, 2):
    random.seed(seed)
    c = [random.randrange(65536) for _ in range(3)]
    tr = P.run(c, 1 << m)
    p = [1, 0]
    th = [(random.randrange(65536), random.randrange(65536)) for _ in range(m)]
    z = comb(tens(th), sum((tr[t] + tr[t + 1] for t in range(1 << m)), []), 6)
    tp = TabP(P, tr)
    sh = []
    st = [0, 0, 0, 0]

    def pr(d):
        a = tp(d)
        q = query_of(P, d, m, 2)
        c2, b = answer(P, m, p, c, q)
        assert a == b and c2 == tr[-1], (d['t'], d.get('w', [0])[0], d['tab']['kind'])
        sh.append((q.dl, q.b, q.line, q.C.shape))
        st[0] = max(st[0], q.dl)
        st[1] = max(st[1], max(q.C.n))
        st[2] = max(st[2], q.C.size)
        st[3] = max(st[3], len(a))
        return a

    cx = Ctx(P, b'x%d' % seed)
    ok, ms = drive(Root(cx, l, c, tr[-1], (th, z)), pr)
    shapes.append(sh)
    print(
        'seed',
        seed,
        cfg,
        ok,
        'msgs',
        len(ms),
        'all equal; depth',
        st[0],
        'del*',
        P.delstar(),
        'tight form',
        (2 * cx.st['nmax'] + 2) * math.ceil(math.log2(math.log2(k2))) + math.ceil(math.log2(m)) + 5,
        'width',
        st[1],
        'size',
        st[2],
        'maxmsg',
        st[3],
        'w',
        (P.L + 1) * 3 << ast,
        '(D+2)(L+1)s',
        (P.D + 2) * (P.L + 1) * 3,
        'shearwires',
        (P.D + 2) * 16 * k2 * (k2.bit_length() - 1),
        flush=True,
    )
print('shape coin-independent', shapes[0] == shapes[1])
