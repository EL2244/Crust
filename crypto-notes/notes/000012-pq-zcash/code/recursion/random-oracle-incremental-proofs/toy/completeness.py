# completeness of the batch protocol; the extension of the hash used in a shear equals the hash on Boolean points
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from batch import *
import random

GA = [(1, 2), (3, 2), (4, 1)]
OUT = [1, 2]  # s=3: v0=nand(u1,u2), v1=nand(v0,u2), v2=nand(v1,u1)
random.seed(1)
# extension equals definition on Boolean points
for kap in (4, 8, 16):
    for _ in range(200):
        P = [random.randrange(65536) for _ in range(kap)]
        u = random.randrange(1, 9)
        v = random.randrange(1, 6)
        w = random.randrange(1 << u)
        o = H([0] * v)
        lib.hx(H(frob(P)), kap, u, H([(w >> i) & 1 for i in range(u)]), v, o)
        assert sum(o[i] << i for i in range(v)) == hb(P, w, v) and max(o) < 2
print('shear extension ok')
for lam, l, ast, Del, k1, k2 in [
    (1, 4, 2, 4, 4, 4),
    (1, 6, 2, 4, 4, 4),
    (1, 7, 3, 4, 8, 8),
    (1, 8, 2, 4, 4, 4),
    (2, 4, 4, 8, 8, 8),
    (2, 5, 4, 8, 8, 8),
    (2, 6, 4, 8, 4, 4),
    (3, 4, 6, 16, 4, 4),
]:
    P = Par(lam, l, ast, Del, k1, k2, GA, OUT)
    m = l * lam
    c = [random.randrange(65536) for _ in range(3)]
    tr = P.run(c, 1 << m)
    th = [(random.randrange(65536), random.randrange(65536)) for _ in range(m)]
    z = comb(tens(th), sum((tr[t] + tr[t + 1] for t in range(1 << m)), []), 6)
    cx = Ctx(P, b'x')
    ok, ms = drive(Root(cx, l, c, tr[-1], (th, z)), TabP(P, tr))
    print(
        (lam, l, ast, Del, k1, k2),
        'D',
        P.D,
        ok,
        cx.why,
        cx.st,
        'msgs',
        len(ms),
        'elems',
        sum(map(len, ms)),
        'bound calls',
        2 * 4**l,
        'R',
        2 * 4**l * (l * l + 2) * (m + 2),
    )
