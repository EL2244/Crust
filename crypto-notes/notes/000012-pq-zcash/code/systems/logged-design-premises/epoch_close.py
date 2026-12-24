# Whose calendar closes an epoch whose old end falls at an upgrade h0?
# A: that of the block just accepted. B: that of the next block (rule B5). C: no upgrade changes timing.
# 'respend' counts schedules in which a name can be inserted after its epoch's tree is fixed, and a later anchor relies
# on that tree.
import random, bisect
from schedules import *


def cit(hs, R, h, l):
    j = bisect.bisect_right(hs, h) - 1
    for i in range(1, j + 1):
        if R[i] is R[i - 1]:
            continue
        f0 = ep(R[i - 1][2], hs[i] - 1)
        if idx(R[i - 1], l) < f0 or idx(R[i], l) < f0 or (l < hs[i] and not all(hs[i] < l + R[k][1] for k in range(i))):
            return False
    return True


for rd in 'ABC':
    rng = random.Random(9)
    n = w = at = miss = 0
    for _ in range(3000):
        hs, R, H = mk(rng)
        n += 1
        if rd == 'C':
            R = [R[0]] * len(R)
        br = lambda h: R[bisect.bisect_right(hs, h) - 1]
        E = [ep(br(h)[2], h) for h in range(H + 1)]
        fix = {}
        for L in range(1, H + 1):
            r = br(L) if rd == 'B' else br(L - 1)
            if ep(r[2], L) > ep(r[2], L - 1):
                fix.setdefault(E[L - 1], L)
        at += any(ep(R[i - 1][2], hs[i]) != ep(R[i][2], hs[i]) for i in range(1, len(hs)))
        C = {h: [l for l in range(max(1, h - br(h)[1] + 1), h + 1) if cit(hs, R, h, l)] for h in range(1, H)}
        late = [h for h in C if C[h] and fix.get(E[h], 10**9) <= h]
        bad = m = False
        for h2 in C:
            for l in C[h2]:
                e = idx(br(h2), l)
                m |= any(fix.get(f, 10**9) > l for f in range(e))
                bad |= any(h1 < h2 and E[h1] < e for h1 in late)
        w += bad
        miss += m
    print(
        'rule',
        rd,
        'schedules',
        n,
        'rules differ on an end at h0',
        at,
        'respend',
        w,
        'record unfixed when read',
        miss,
        flush=True,
    )
