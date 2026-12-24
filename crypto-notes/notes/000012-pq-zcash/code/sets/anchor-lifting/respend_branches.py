# ideal-proof toy of the epoch-validity rule, the window and the anchor rule. One note born in block b; all pairs of
# spends (h,l,e,p,lo,hi). Pruned sets.
import itertools


def mk(ends):
    ep = lambda h: sum(h >= x for x in ends)
    return ep


def run(name, ends, rules, joiner=False, own_h=False, mut='', H=26):
    # rules: list of (h0,gam,Lam); rule in force at h = last with h0<=h
    ep = mk(ends)
    R = lambda h: [r for r in rules if r[0] <= h]

    def heldN(f, h):  # set f is held at h iff never dropped: kept while any rule so far asks
        for t in range(h + 1):
            if f < len(ends) and all(t >= ends[f] + g + L - 1 for _, g, L in R(t)):
                return False
        return True

    def heldA(l, h):
        for t in range(l, h + 1):
            if all(t >= l + L for _, g, L in R(t)):
                return False
        return True

    def epoch_ok(h, e, p):
        h0, g, L = R(h)[-1]
        if mut != 'idx' and e > ep(max(h - g, 0)):
            return False
        if mut == 'idx' and e > ep(h) + 1:
            return False
        if mut != 'end' and e < len(ends) and not h < ends[e] + g + L - 1:
            return False
        if mut != 'p' and ep(h) > e + p:
            return False
        if mut != 'f0' and any(r[0] > 0 and e < ep(r[0] - 1) for r in R(h)):
            return False
        return True

    def win(hb, l):  # some window valid in block hb holds anchor l (or slip)
        h0, g, L = R(hb)[-1]
        if not (l <= hb < l + L):
            return False
        for k, r in enumerate(R(hb)):
            if r[0] > 0 and l < r[0] and mut != 'cit' and not all(r[0] < l + q[2] for q in R(hb)[:k]):
                return False
        return True

    def ok_anchor(h, l):
        if joiner and not own_h:
            return any(win(hb, l) for hb in range(H))
        return win(h, l)

    sp = [
        (h, l, e, p)
        for h in range(H)
        for l in range(H)
        for e in range(len(ends) + 1)
        for p in (0, 1)
        if epoch_ok(h, e, p) and ok_anchor(h, l)
    ]
    dbl = unheld = pairs = 0
    ex = None
    for h, l, e, p in sp:
        if not joiner and (not all(heldN(e + i, h) for i in range(p + 1)) or not heldA(l, h)):
            unheld += 1
    S = sorted({(h, e, p, max(l2 for (h2, l2, e2, p2) in sp if (h2, e2, p2) == (h, e, p))) for (h, l, e, p) in sp})
    for b in range(H):
        be = ep(b)
        for a, c in itertools.product(S, S):
            if a[0] > c[0] or a[3] <= b or c[3] <= b:
                continue
            pairs += 1
            i = ep(a[0]) - a[1]
            if not 0 <= i <= a[2]:
                filed = None  # nothing to file
            else:
                filed = ep(a[0])
            h, e, p, _ = c
            hit = filed is not None and (
                (be <= filed < e and ends[filed] <= h) or (e <= filed <= e + p and (joiner or heldN(filed, h)))
            )
            if not hit:
                dbl += 1
                ex = ex or (b, be, a, c)
    print(
        '%-34s spends %5d pairs %7d respends %6d reads of dropped state %4d' % (name, len(sp), pairs, dbl, unheld),
        ex or '',
    )


E = [8, 16, 24]
run('all tests', E, [(0, 2, 4)])
for m in ('idx', 'end', 'p'):
    run('mutant drop ' + m, E, [(0, 2, 4)], mut=m)
run('joiner, window at any height', E, [(0, 2, 4)], joiner=True)
run('joiner, window at own h', E, [(0, 2, 4)], joiner=True, own_h=True)
for h0 in (8, 9, 13, 14, 16):
    for g2, L2 in ((0, 2), (1, 7), (4, 4), (0, 8), (2, 6)):
        run('branch %d to %d,%d' % (h0, g2, L2), E, [(0, 2, 4), (h0, g2, L2)])
run('branch, drop e>=f0', E, [(0, 2, 4), (14, 1, 7)], mut='f0')
run('branch, drop citable', E, [(0, 2, 4), (14, 1, 7)], mut='cit')
run('two branches', E, [(0, 2, 4), (9, 0, 2), (12, 1, 7)])
