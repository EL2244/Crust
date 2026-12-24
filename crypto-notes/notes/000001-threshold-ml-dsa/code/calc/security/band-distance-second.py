#!/usr/bin/env python3
"""A second count of two means over a uniform A: Table 1 of proofs/band-opening.md and the same mean for a signer that leaves top bits of its masks unsent.

Run: python3 band-distance-second.py   (about four minutes)

It follows Lemma 3 of proofs/band-opening.md, and shares no code with ladder-band-distance.py or another script of this tree.
It takes the same kinds of bounds as that script (weighted squares as in proofs/silent-norms.md) and reads the same lemmas,
so a fault in a lemma would show in both. It computes in doubles, with no interval bounds.
Steps: moduli and weighted squares for each number s of slots, runs at the real power 256/s, and subrings up to s = 24. It takes no
step on boxes in ideals. The mean of 1/weight is read at its largest value over all smaller bands within the cap, so it needs no
claim on the rates at which that mean is largest. A sum of powers over Z_q is bounded by moving each value to two knots beside it with the
same mean, which can only raise a sum of convex powers. Three steps are sharper than the lemmas: the tail of J_0 is the binomial sum itself,
a window in two intervals takes the bounds of two() and stopped(), and the factor for the third type is paid for each member at the chance of its own side.
All figures are log2 of upper bounds, rounded up. The rows of band opening are compared with ladder-band-distance.out. The tail decides the
first and the third, so their sums on opened views are compared too. The rows of unsent bits are compared with no other output.
Controls: two identities and two direct sums for the knots, a double sum for the mean of 1/weight, and four rows that must have no bound.
"""
import re
import sys
from math import ceil, comb, inf, log, pi
from pathlib import Path

import numpy as np

Q, N, BETA, NY, NW = 8380417, 256, 196, 1280, 1536
LN2, STEP, FLOOR = log(2), 0.002, 1e-18
ANGLE = pi * np.arange(1, (Q + 1) // 2) / Q          # x = 1 to (q - 1)/2; each x stands for x and -x
SINE = np.sin(ANGLE)
SLOTS = np.arange(1, N + 1)
HEAD = np.array([log(comb(N, s)) - 5 * s * log(Q) for s in SLOTS])
add = np.logaddexp


def total(v, axis=None):
    top = np.max(v, axis=axis, keepdims=True)
    return np.squeeze(top, axis) + np.log(np.sum(np.exp(v - top), axis=axis))


def one(W):
    """The modulus of the mean character on W consecutive values."""
    return np.abs(np.sin(W * ANGLE)) / (W * SINE)


def two(W):
    """A falling bound on that modulus for W values in two intervals."""
    return np.minimum(1, 2 * np.sin(np.minimum(W * ANGLE / 2, pi / 2)) / (W * SINE))


class Sum:
    """Sums of powers of an envelope phi <= 1 with phi(0) = 1, over x other than 0, as masses on knots."""

    def __init__(self, knots, mass):
        self.knots, self.mass = knots, mass

    @staticmethod
    def of(phi):
        phi = np.clip(phi, FLOOR, 1)
        i = np.floor(-np.log(phi) / STEP).astype(np.int64)
        hi, lo = np.exp(-STEP * i), np.exp(-STEP * (i + 1))
        up = np.clip((phi - lo) / (hi - lo), 0, 1)
        mass = np.bincount(i, up, i.max() + 2) + np.bincount(i + 1, 1 - up, i.max() + 2)
        keep = np.nonzero(mass)[0]
        return Sum(np.exp(-STEP * keep), 2 * mass[keep])

    def lifted(self, r):
        """The envelope (1 - r) phi + r."""
        return Sum((1 - r) * self.knots + r, self.mass)

    def excess(self, powers):
        """ln of Z(m) - 1 for each power m >= 1."""
        return total(np.outer(powers, np.log(self.knots)) + np.log(self.mass), 1)


def runs(excess):
    """ln of Z(256/s)^s - 1, which bounds the sum over the nonzero elements of an ideal on s slots."""
    t = SLOTS * np.log1p(np.exp(np.minimum(excess, 40)))
    return t + np.log(-np.expm1(-t))


def reach(s, D):
    """The least integer at or above q^(1 - s/D) / sqrt(D)."""
    r = int(Q ** (1 - s / D) / D ** 0.5) - 2
    r = max(r, 1)
    while (r * r * D) ** D < Q ** (2 * (D - s)):
        r += 1
    return r


def ideal(phi, last=24):
    """The bound by runs, lowered by subrings for s up to last."""
    z, beyond = Sum.of(phi), np.maximum.accumulate(phi[::-1])[::-1]
    best = runs(z.excess(N / SLOTS))
    for s in range(1, last + 1):
        share = np.arange(1, 50) / 50
        share = share[(1 - share) * N / s >= 1]
        rest = s * add(0, z.excess((1 - share) * N / s))
        for D in (2, 4, 8, 16, 32, 64, 128):
            if D > s:
                best[s - 1] = min(best[s - 1], np.min(share * ceil(N / (D * s)) * log(beyond[reach(s, D) - 1]) + rest))
    return best


def mean(uy, uw):
    """ln of binom(256, s) q^(-5s) Theta^5 (Theta'^6 - 1), from ln(Theta - 1) and ln(Theta' - 1); the last axis is s."""
    t = 6 * add(0, uw)
    return HEAD + 5 * add(0, uy) + np.where(uw < -30, uw + log(6.000001), t + np.log(-np.expm1(-np.maximum(t, 1e-14))))


def binomial(n, p, K):
    """ln of the chances of 0 to K - 1 members, of K or more, and of more than K."""
    k = np.arange(n + 1)
    each = np.array([log(comb(n, i)) for i in k]) + k * log(p) + (n - k) * log(1 - p)
    return np.append(each[:K], total(each[K:])), total(each[K + 1:])


def capped(first, second, x1, x2):
    """ln of the mean of X1^i X2^min(j, K - i) for X1 >= X2, with i and j cut at K; x1 and x2 are logarithms."""
    K = len(first) - 1
    k = np.arange(K + 1)
    under = np.append(-inf, add.accumulate(second + k * x2)[:-1])          # j < c
    over = add.accumulate(second[::-1])[::-1] + k * x2                     # j >= c counts as c
    return total(first + k * x1 + add(under, over)[::-1])


def inverse_weight(cy, cw, K, ry, rw, gy, gw):
    """ln of the mean of 1/weight for all pairs of weights; gy and gw are ln of the further factor for each member."""
    py, pw = binomial(NY, cy, K)[0], binomial(NW, cw, K)[0]
    xy, xw = np.log((1 - ry) / ry) + gy, np.log((1 - rw) / rw) + gw
    out = np.array([[capped(py, pw, a, b) if a >= b else capped(pw, py, b, a) for b in xw] for a in xy])
    return out - NY * np.log1p(-ry)[:, None] - NW * np.log1p(-rw)[None, :]


def squares(price, uy, uw):
    """For each s the least bound over all pairs of weights."""
    best = np.full(N, inf)
    for a in range(len(uy)):
        best = np.minimum(best, np.min(price[a][:, None] + mean(uy[a], uw), axis=0) / 2)
    return best


def grid(top, step):
    r = 2.0 ** -np.arange(4, 23, step)
    return np.append(top, r[r < top]) if top < 1 / 16 else r


def mix(parts, f):
    """The mean of f(W) over lengths W with their chances."""
    return sum(p * f(W) for W, p in parts)


def stopped(ly, lw, K1):
    """Step 3: the gap and the tail for views above the cap. ly and lw list the lengths of a window with their chances, longest first."""
    split, cross = 8 * (ly[0][0] - 1) / Q, 16 * (lw[0][0] - 1) / Q
    few = mean(ideal(mix(ly, lambda W: (1 - split) * one(W) + split * two(W))), ideal((1 - cross) * mix(lw, one) + cross))
    parts = []
    for W, p in ly:      # a squared modulus on two intervals lies under two(W)^2 and sums to q/W, so it is worst packed round zero
        wide = two(W) ** 2
        wide[np.searchsorted(1 + 2 * np.cumsum(wide), Q / W) + 1:] = 0
        parts += [log(p * (1 - split)) + Sum.of(one(W) ** 2).excess(N / SLOTS), log(p * split) + Sum.of(wide).excess(N / SLOTS)]
    uy = runs(total(np.array(parts), 0))
    r, base = grid(cross, 0.25), Sum.of(mix(lw, lambda W: one(W) ** 2))
    law, tail = binomial(NW, cross, K1)
    price = np.array([total(law + np.arange(K1 + 1) * log((1 - x) / x)) - NW * log(1 - x) for x in r])
    uw = np.array([runs(base.lifted(x).excess(N / SLOTS)) for x in r])
    return total(np.minimum(few, squares(price[None, :], [uy], uw))), tail, uy, base


def side(lengths, chance, left, third, step):
    """Weights, further factors and sums for one side. left: values of a mask that stay hidden in the band; third: chance of the third type."""
    shut = mix(lengths, lambda W: one(W) ** 2)
    r = grid(chance, step)
    if left == 1:
        base = Sum.of(shut)
        return r, 0 * r, np.array([runs(base.lifted(x).excess(N / SLOTS)) for x in r])
    fine, out = one(left) ** 2, []
    for t in (2 ** -7.5, 2 ** -6):
        out += [(x, log((1 + third / t) / (1 - t)), runs(Sum.of((1 - x) * shut + x * ((1 - t) * fine + t)).excess(N / SLOTS))) for x in r]
    return tuple(np.array(v) for v in zip(*out))


def opened(ly, lw, cy, cw, sy, sw, K0):
    few = mean(ideal((1 - cy) * mix(ly, one) + cy), ideal((1 - cw) * mix(lw, one) + cw))
    many = squares(inverse_weight(cy, cw, K0, sy[0], sw[0], sy[1], sw[1]), sy[2], sw[2])
    return np.minimum(few, many)


def up(x):
    """A natural logarithm as log2, rounded up to a tenth."""
    return f"{ceil(10 * x / LN2) / 10:.1f}"


def show(name, each, stop, tail):
    """Prints a row, and returns log2 of its bound and of its sum on opened views."""
    eta = total(np.array([total(each) - LN2, stop, tail]))
    print(f"{name}: " + (up(eta) if eta < 0 else "no bound") + f"; opened views {up(total(each))} (s = {np.argmax(each) + 1} decides, "
          f"s = 256 gives {up(each[-1])}); stopped views {up(stop)}, tail {up(tail)}, both {up(add(stop, tail))}", flush=True)
    return eta / LN2, total(each) / LN2


def band(a, b, K0, K1):
    W, V = 2 ** a, 2 ** b
    ly, lw, cy, cw = [(W, 1)], [(V, 1)], (8 * (W - 1) + 16 * BETA) / Q, (32 * (V - 1) + 6416) / Q
    each = opened(ly, lw, cy, cw, side(ly, cy, 1, 0, 0.25), side(lw, cw, 1, 0, 0.25), K0)
    return show(f"band opening {a}, {b}; caps {K0}, {K1}", each, *stopped(ly, lw, K1)[:2])


def as_written():
    """The first row with the classes and the values of alpha in the text of the proof, and subrings up to s = 6.
    Powers stay real, and windows in two intervals take the bound of this script, which is sharper than the product in step 3."""
    W, V, K0, K1 = 2 ** 15, 2 ** 13, 120, 145
    cy, cw, cross = (8 * (W - 1) + 16 * BETA) / Q, (32 * (V - 1) + 6416) / Q, 16 * (V - 1) / Q
    few = total(mean(ideal((1 - cy) * one(W) + cy, 6), ideal((1 - cw) * one(V) + cw, 6))[:85])
    _, _, wrapped, gw = stopped([(W, 1)], [(V, 1)], K1)
    gy = Sum.of(one(W) ** 2)
    u = lambda base, al: runs(base.lifted(al / (1 + al)).excess(N / SLOTS))
    seen = [(total(mean(u(gy, al), u(gw, al))[lo - 1:hi]) - K0 * log(al) + (NY + NW) * log(1 + al)) / 2 for al, lo, hi in ((2 ** -8, 86, 128), (2 ** -16, 129, 256))]
    stop = [(total(mean(wrapped, u(gw, al))[lo - 1:hi]) - K1 * log(al) + NW * log(1 + al)) / 2 for al, lo, hi in ((2 ** -7, 86, 128), (2 ** -13, 129, 160), (2 ** -14, 161, 256))]
    tail = NW * log(1 + 5 * cross) - 146 * log(6)
    sums = total(np.array([few - LN2, *(x - LN2 for x in seen), few, *stop]))
    bits = lambda v: ", ".join(up(x) for x in v)
    print(f"the first row with the constants of the proof: {up(add(sums, -208 * LN2))}, of which the sums give {up(sums)} and the rest is the term 2^-208; "
          f"few slots {up(few)}, squares {bits(seen)}; step 3 {bits(stop)}, tail {up(tail)}", flush=True)
    return add(sums, -208 * LN2) < -200 * LN2 and tail < -208 * LN2


def double_sum(cy, cw, K, ry, rw):
    """The mean of 1/weight again, over all pairs of counts. The best smaller band fills one side first."""
    i, j = np.arange(NY + 1)[:, None], np.arange(NW + 1)[None, :]
    xy, xw = log((1 - ry) / ry), log((1 - rw) / rw)
    a, b = np.minimum(i, K), np.minimum(j, K)
    best = np.maximum(a * xy + np.minimum(j, K - a) * xw, b * xw + np.minimum(i, K - b) * xy)
    law = lambda n, p: np.array([log(comb(n, k)) + k * log(p) + (n - k) * log(1 - p) for k in range(n + 1)])
    return total((law(NY, cy)[:, None] + law(NW, cw)[None, :] + best).ravel()) - NY * log(1 - ry) - NW * log(1 - rw)


def cells(top, unit):
    """Lengths of the hidden part of a mask for cells with 23 - top unsent bits, of which unit values go to the refinement. The last cell is short."""
    full, last = 2 ** (23 - top), Q % 2 ** (23 - top)
    W = last // unit
    assert last == unit * W + 1
    return [(full // unit, 1 - last / Q), (W + 1, (W + 1) / Q), (W, (unit - 1) * W / Q)]


LY, LW = cells(5, 8), cells(6, 16)
CY, CW = (2 ** 19 + 16 * BETA + 2 * 64 + 1) / Q, (2 ** 19 + 32 * BETA + 2 * 128 + 65) / Q
LOW_Y, LOW_W = 2 * (2 ** 18 - 8191) + 16 * BETA + 2 * 64 - 2, 2 * (2 ** 17 - 8191) + 32 * BETA + 2 * 128 - 2      # arcs of two short cells that are not inside
seen = {}


def unsent(k, kw, K0):
    """k and kw bits stay unsent in the band; 0 opens it whole."""
    for key, lengths, chance, unit, low in ((("y", k), LY, CY, 8, LOW_Y), (("w", kw), LW, CW, 16, LOW_W)):
        if key not in seen:
            seen[key] = side(lengths, chance, max(2 ** key[1] // unit, 1), 2 ** key[1] / low + 1 / lengths[-1][0], 0.5 if key[1] else 0.125)
    if "stop" not in seen:
        seen["stop"] = stopped(LY, LW, 160)[:2]
    return show(f"unsent bits, {k} and {kw} left; cap {K0}", opened(LY, LW, CY, CW, seen["y", k], seen["w", kw], K0), *seen["stop"])


def check(text, good):
    print(("ok   " if good else "FAIL ") + text, flush=True)
    return good


if __name__ == "__main__":
    W = 2 ** 13
    g = one(W)
    second, fourth = 1 + np.exp(Sum.of(g).excess(np.array([2.0, 4.0])))
    good = check("the knots give the sums of g^2 and g^4 from above, within 0.001%", 0 < second * W / Q - 1 < 1e-5 and 0 < fourth * 3 * W ** 3 / (Q * (2 * W * W + 1)) - 1 < 1e-5)
    direct = [(np.exp(Sum.of(g ** p).lifted(r).excess(np.array([m]))[0]), 2 * np.sum(((1 - r) * g ** p + r) ** m)) for p, r, m in ((1, 0.03, 42.7), (2, 2 ** -9, 1.7))]
    good &= check("and two direct sums over Z_q, within 0.1%", all(0 <= a / b - 1 < 1e-3 for a, b in direct))
    pairs = ((2 ** -19, 2 ** -17), (2 ** -10, 2 ** -20), (2 ** -5, 2 ** -5))
    good &= check("the mean of 1/weight meets a double sum over both counts at three pairs of weights",
                  all(abs(inverse_weight(CY, CW, 190, np.array([a]), np.array([b]), 0, 0)[0, 0] - double_sum(CY, CW, 190, a, b)) < 1e-6 for a, b in pairs))
    rows, views = zip(*(band(*row) for row in ((15, 13, 120, 145), (15, 12, 90, 105), (14, 13, 105, 132), (13, 13, 80, 100), (15, 12, 130, 110))))
    first, there = zip(*((int(x), int(y)) for x, y in re.findall(r"eta (-?\d+); opened views (-?\d+)", Path(__file__).with_name("ladder-band-distance.out").read_text())))
    good &= check("the first three rows lie under the %d, %d and %d of the first script, by less than 1.5 bits" % first[:3], all(0 <= y - x < 1.5 for x, y in zip(rows[:3], first)))
    good &= check("and their sums on opened views lie under its %d, %d and %d, by less than 2 bits" % there[:3], all(0 <= y - x < 2 for x, y in zip(views[:3], there)))
    good &= check("control: the last two rows have no bound", min(rows[3:] + first[3:]) > 0)
    good &= check("the constants of the proof give a mean under 2^-200", as_written())
    rows = [unsent(*row)[0] for row in ((6, 6, 190), (7, 6, 195), (0, 0, 190), (6, 6, 240))]
    good &= check("the first two rows lie under 2^-221", max(rows[:2]) < -221)
    good &= check("control: a cap of 240 has no bound, and whole openings lose over 100 bits", rows[3] > 0 and rows[2] > rows[0] + 100)
    good &= check("control: one bit less on the second mask leaves no bound at band opening's caps", band(15, 12, 120, 145)[0] > 0)
    sys.exit(0 if good else 1)
