# Rate of the event x_0 in S + ball(R_0) for unissued pairs with r at full norm, against p_0. usage: toy_event.py SET
# KEYS
import sys
from toy import *

w = sys.argv[1]
P = SM[w]() if w in SM else mk(w[:3], int(w[4:]))
s = S(P)
oms = [P.w()] + [side(P, t) for t in (-3, -1)]
U = {}
r = np.zeros(P.n, I)
r[: P.Br2] = 1
r = r.reshape(P.ka, P.nu)
red = lambda h: (h + P.p // 2) % P.p - P.p // 2
for i in range(1, int(sys.argv[2]) + 1):
    tg = b'w%d' % i
    a = good(s, tg)
    e = np.zeros((2, P.k), I)
    e[0, 0] = 1
    hm = np.zeros((2, P.k), I)
    hm[:, : P.k // 2] = P.p // 2
    for kd, kw in dict(alpha=dict(al=b'x'), g=dict(g=b'z' * 32), h1=dict(h=red(a['h'] + e)), hmax=dict(h=hm)).items():
        cl = s.clue(a, tg, r=r, **kw)
        ok, nm = s.rel(*cl)
        if ok and nm != (a['l'], a['h'].tobytes()):
            assert s.ident(a, *cl, tg)[0]
            z = U.setdefault(kd, np.zeros(7, I))
            z += [1] + [s.dist(s.last, o, sh) <= P.R1 + P.RM(0) for o in oms for sh in (0, -1)]
z = sum(U.values())
print(
    w,
    'p_0',
    [float('%.3g' % 2 ** P.lp(o)) for o in oms],
    {k: (int(v[0]), np.round(v[1:] / v[0], 3).tolist()) for k, v in U.items()},
    'all',
    z[0],
    np.round(z[1:] / z[0], 4),
)
