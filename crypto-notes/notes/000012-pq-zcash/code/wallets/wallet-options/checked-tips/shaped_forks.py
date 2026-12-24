# Shaped forks, false points, back-dates and padded forks against the tip client. Usage: shaped_forks.py sampled|full
import sys

sys.argv = ["client", "0", "7", sys.argv[1]]
from client import *

N = 60


def shaped(hc, a, l, T, W):
    cv = cover(a, a + l)
    c = 0
    while sum(min(z, c + 1) for p, z in cv) <= W and c < l:
        c += 1
    heavy = set()
    for p, z in cv:
        heavy |= set(range(p, p + min(z, c)))
    ch = Chain(hc, a)
    for i in range(a, a + l):
        ch.add(10**6 if i in heavy else 1, T, H("false", i), True, R)
    return ch, len(heavy)


def honest(n, bd=0, sh=0, one=None):
    c = Chain()
    T = 0
    for h in range(n):
        T += R.expovariate(1)
        c.add(10**6, 0 if h == one else T - (bd if R.random() < sh else 0), H("true", h), True, R)
    return c, T


for it in range(N):
    hc, T = honest(A0 + R.randrange(500, 800))
    n = len(hc.h)
    pt = point(hc, A0)
    ck = T + R.expovariate(1)
    age = ck - hc.h[A0 - 1].tm
    if MODE == "sampled" and it < 20:
        for be in (0.27, 0.30, 0.33, 0.36):
            for mul in (1, 2, 16):
                c, w = shaped(hc, A0, (n - A0) * mul, T, be * age)
                b = client(pt, c, ck, 100, R)
                rec("shaped fork rate %.2f len x%d K=100" % (be, mul), bad(hc, c, b))
            c, _ = fork(hc, A0, int(be * age), T, T, lambda i: 10**6, 1)
            rec("control unshaped rate %.2f" % be, bad(hc, c, client(pt, c, ck, 100, R)))
    # can a liar who withholds up to 23 blocks move the credited block b, if a true source is heard too?
    b0 = multi(pt, [hc], ck)
    s = set()
    for z in range(0, 24):
        r = multi(pt, [hc, Chain(hc, n - z)], ck)
        if r:
            s.add(r[0])
    rec("liar withholds blocks, true source heard: credited block moves", len(s) > 1)
    r = multi(pt, [hc, Chain(hc, n - 6)], ck)
    rec("anchor moves back", r and b0 and r[0] < b0[0])
    # false point, true source heard
    c, _ = fork(hc, A0 - 40, n - A0 + 40, hc.h[A0 - 41].tm, T, lambda i: 1, 1)
    fp = point(c, A0)
    r = multi(fp, [c, hc], ck)
    rec("false light point + true source: liar accepted", r and bad(hc, r[1], r[0]))
    # back-dates
    for bd in (16, 32, 64, 128):
        h2, T2 = honest(n, bd, 0.05)
        rec(
            "5%% of true rows back-dated %d: void" % bd, client(point(h2, A0), h2, T2 + R.expovariate(1), 24, R) is None
        )
    # whose list is taken if the true tip is back-dated? The fork is 12 blocks deep, so both lists credit the same block.
    # Ties go to the first list, so the true one comes first. The control runs on the same draws.
    h3 = Chain(hc, n - 1)
    h3.add(10**6, T - 40, H("true", n), True, R)
    c, _ = fork(hc, n - 12, 12, hc.h[n - 13].tm, T, lambda i: 10**6, 1)
    st = R.getstate()
    r = multi(pt, [hc, c], ck)
    rec("paid fork of 12 rows, control with no back-dating: list of the fork taken", r and r[1] is c)
    R.setstate(st)
    r = multi(pt, [h3, c], ck)
    rec("paid fork of 12 rows, true tip back-dated 40: list of the fork taken", r and r[1] is c)
    # paid rows on top of light padding
    c, _ = fork(hc, n, 5000, T, T, lambda i: 10**6 if i >= 4990 else 1, 1)
    b = client(pt, c, ck, 24, R)
    rec("10 paid rows over 4990 light: accepted", bad(hc, c, b))
    c, _ = fork(hc, n, 200, T, T, lambda i: 10**6 if i >= 188 else 1, 1)
    b = client(pt, c, ck, 24, R)
    rec("12 paid rows over 188 light: accepted", bad(hc, c, b))
    SOLVED.clear()
for k, v in res.items():
    print(k, v[0], "of", v[1])
