"""Exact checks of the lemmas of proofs/glaze-pooled-levers.md, each with a control that must fail.

Run: python3 pooled_levers_lemmas.py   (seconds)
1 The coarse first test. 2 The wide circle with no guard and a merged first level. 3 The cover that travels with the last test, at the real prime. 4 MACs from copies, and the rule on layouts.
"""
import random
import numpy as np

ok, rnd = True, random.Random(1)
UNIT = 8      # points of the grid in one unit


def masses(lengths, shifts, first, units, circle, start, gap=0, guard=True, merged=0):
    """The outcome at each point of a grid that spans the given units. A boundary says above if u - S - x - 1, modulo the circle, is under half of it. Returns the boundaries, the points, the outcomes (k, or -1 high, -2 low, -3 guarded) and a mask of the points whose merged verdicts are out of order."""
    K, S = len(lengths), np.concatenate([[19 * UNIT], 19 * UNIT + np.cumsum(lengths)])
    u = start + np.arange(units * UNIT)
    above = lambda i, x: ((u - S[i] - x - 1) % (circle * UNIT)) < circle * UNIT // 2
    top = above(K, gap + first)
    A = np.array([above(i, shifts[i]) for i in range(K)] + [top])
    odd = (np.diff(A[[K * j // merged for j in range(1, merged + 1)]].astype(int), axis=0) > 0).any(0) if merged else np.zeros(len(u), bool)
    dead = ~top & guard & ((S[K] - u) % (4 * units * UNIT) > 1.5 * units * UNIT) & (S[K] > u)
    lo, hi = np.zeros(len(u), int), np.full(len(u), K)
    while (hi - lo > 1).any():
        mid = (lo + hi) // 2; up = A[mid, np.arange(len(u))] | (hi - lo <= 1)
        lo, hi = np.where(up & (hi - lo > 1), mid, lo), np.where(~up, mid, hi)
    k = np.where(top, -1, np.where(dead, -3, np.where((hi == 1) & ~A[0], -2, hi)))
    return S, u, k, odd


def linear(units, circle, gap, trials, total, guard=True, merged=0):
    """The largest error in points (an excess of a real mass over its ideal one, an offset under zero, or for a total under .9 a shortfall), and the count of patterns that are not monotone."""
    worst, odd = 0, 0
    for _ in range(trials):
        w = np.array([rnd.random() + .2 for _ in range(8)]); L = np.maximum((w / w.sum() * total * units * UNIT).astype(int), 33)
        x = [-rnd.choice((0, 16)) for _ in range(8)]; xc = -rnd.choice((0, 537 * UNIT)) if gap is not None else -rnd.choice((0, 16))
        S, u, k, o = masses(L, x, xc, units, circle, rnd.choice((0, 16 * UNIT - 1)), (gap or 0) * UNIT, guard, merged)
        edge = list(S[:8] + np.array(x)) + [S[8] + (gap or 0) * UNIT + xc]
        for j in range(1, 9):
            off = u[k == j] - edge[j - 1]
            worst = max(worst, (k == j).sum() - (edge[j] - edge[j - 1]), -off.min() if len(off) else 0)
            if total < .9:      # the offset must cover the interval but for 2.1 units
                worst = max(worst, L[j - 1] - 17 - (off.max() if len(off) else 0), edge[j] - edge[j - 1] - (k == j).sum())
        odd += o.sum()
    return int(worst), int(odd)


a, b = linear(2 ** 15, 2 ** 16, 538, 40, .6)[0], linear(2 ** 15, 2 ** 16, 0, 40, .6)[0]
c, d = linear(2 ** 15, 2 ** 16, 538, 40, 2.6)[0], linear(2 ** 15, 2 ** 16, 538, 40, 2.6, guard=False)[0]
print("1 coarse test: excess %d points with the gap, control with none %d; at S_K = 2.6R %d with the guard, control with none %d" % (a, b, c, d))
ok &= a <= 1 and b > 1000 and c <= 1 and d > 1000
a, b, c = linear(2 ** 14, 2 ** 16, None, 40, .6, False, 4), linear(2 ** 14, 2 ** 16, None, 40, 1.9, False, 4), linear(2 ** 14, 2 ** 16, None, 40, 2.6, False, 4)
d, e = linear(2 ** 15, 2 ** 16, None, 40, 1.5, True, 4), linear(2 ** 14, 2 ** 16, 538, 40, 1.9, False)
print("2 wide circle: excess and odd patterns %s at 0.6R, %s at 1.9R, %d with a coarse test; controls: %s at 2.6R, and %s for a merged level on the narrow circle at 1.5R" % (a, b, e[0], c, d))
ok &= a[0] <= 1 and b[0] <= 1 and a[1] == b[1] == 0 and e[0] <= 1 and c[0] + c[1] > 1000 and d[1] > 1000
P, T = 524243 * 2 ** 53 + 1, 17


def extend(vec, points):
    n = len(vec); out = []
    for x in range(1, points + 1):
        s = 0
        for i in range(n):
            num = den = 1
            for j in range(n):
                if j != i:
                    num, den = num * (x - j - 1) % P, den * (i - j) % P
            s += vec[i] * num * pow(den, -1, P)
        out.append(s % P)
    return out


def cover(old, err, beta, flip, guess=None, joined=False, points=T + 6, read=True):
    """The vector under the cover after a report: the earlier check (4), the last opening (2), b - 1 (1). Returns how many points are nonzero."""
    D = [rnd.randrange(P), rnd.randrange(P)]
    b = beta ^ flip
    last = [(-err * x + (guess or [0, 0])[i]) % P for i, x in enumerate(D)]
    if joined:      # control: b - 1 under Delta in the sum that also holds the last opening, with known weights 3 and 5
        last, tail = [(-(3 * err + 5 * (1 - b)) * x) % P for x in D], 0
    else:
        tail = (b - 1) % P
    check = [old * D[0] % P, old * D[1] % P, 2 * old * D[0] % P, 7 * old * D[1] % P] if read else []      # control: the cover leaves the earlier check out
    return sum(y != 0 for y in extend(check + last + [tail], points))


true, refuse, lie, early = cover(0, 0, 1, 0), cover(0, 0, 0, 0), min(cover(0, rnd.randrange(1, P), 0, 1) for _ in range(20)), cover(5, 0, 1, 0)
skip = cover(5, 0, 1, 0, read=False)      # control: an earlier lie that the check does not read leaves the vector of a true pass
vec = extend([0] * 6 + [P - 1], T + 6); keys = [[rnd.randrange(P) for _ in vec] for _ in range(2)]
fold = lambda ks, entry: [sum(entry(i, j) * k * y for j, (k, y) in enumerate(zip(ks, vec), 1)) % P for i in range(1, T + 1)]
hidden = [sum(x != 0 for x in fold(keys[0], e)) for e in (lambda i, j: pow(j, i - 1, P), lambda i, j: pow(i - 1, j - 1, P))]
print("3 seeds covered on a refusal: %d of 17 with entries j^(i-1); control, nodes 0 to 16 on the rows, %d" % tuple(hidden))
ok &= hidden == [17, 16] and skip == 0
fit, few = cover(0, -5 * pow(3, -1, P) % P, 0, 0, joined=True), cover(0, 0, 0, 0, points=T + 5)
print("3 nonzero points of 23: %d on a true pass, %d on a refusal, %d or more on a false last report, %d on an earlier lie; controls: %d if one sum holds both, %d on 22 points" % (true, refuse, lie, early, fit, few))
ok &= true == 0 and min(refuse, lie, early) >= T and fit == 0 and few < T


def rows(group, carry=0):
    """Largest row sum of B^2 for one multiplier with eight signs, if each copy of t and of Delta t meets group signs."""
    n = 8 // group; B = np.zeros((8 + 3 * n + 3, 8 + 3 * n + 3), int)
    for j in range(8):
        B[j, j] = 2
        for c in range(3):
            B[j, 8 + 3 * (j // group) + c] = B[8 + 3 * (j // group) + c, j] = 1
    if carry:      # bit 0 also meets the mask under which its own multiplier is formed
        return 2 * (B[0].sum() + 1) + 1 + 3 * group
    B[-3, -2] = B[-2, -3] = B[-3, -1] = B[-1, -3] = 1
    top = (B @ B).sum(1); top[-3] = 24      # the copy of t that meets the two keys, each of which meets twelve values
    return top.max()


t, s, D, a_ = (rnd.randrange(P) for _ in range(4))
same = all((a_ * x + (D * t - a_) * x - D * (t * x)) % P == 0 for x in (0, 1))
print("4 the identity holds: %s; largest row sum %d with copies for four signs; controls, one copy for eight, %d, and a carry bit with no copy of its own, %d (cap 24)" % (same, rows(4), rows(8), rows(4, 1)))
ok &= same and rows(4) <= 24 < min(rows(8), rows(4, 1))
print("all hold" if ok else "FAILED")
raise SystemExit(0 if ok else 1)
