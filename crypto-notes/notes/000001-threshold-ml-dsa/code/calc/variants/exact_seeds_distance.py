"""The exact signer on seeds (proofs/yedoma.md): log2 of bounds on means, over a uniform A, of three distances.

Run: python3 exact_seeds_distance.py          (about two minutes)

window:  y whole but for its near places, w1, the low part under a window of W values, and the masks on a set of places.
hidden:  w1 and w at its near places, beside the kept polynomials of y, when only L fresh polynomials stay hidden.
picked:  the first view, when an adversary picks K more places at which the masks open.
It takes the sums of sealed_gate_distance.py. Controls: that file's row for 18 and 11 bits (-266), the envelopes of exact tests
(-395.4), a window that is too narrow, a cap that is too large and one hidden polynomial, where the bound must be empty.
"""
import math
import sys
from math import log2
from pathlib import Path

import numpy as np

sys.path[:0] = [str(Path(__file__).resolve().parent)]
import sealed_gate_distance as SG
from sealed_gate_distance import Envelope, exact, falling, hist, ladd, lC, n, q

Y, G, NEAR, KY = 2**20, 523776, 1024, 70      # KY caps the near places of y
lse = lambda v: v.max() + log2(np.sum(2**(v - v.max())))
total = lambda vs: lse(np.array(list(vs)))
bad, memo = [], {}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def shape(W):      # histograms of the modulus on W consecutive values and of its square, and a falling bound
    if W not in memo: e = exact(W); memo[W] = hist(e), hist(e * e), falling(W)
    return memo[W]


def term(s, g, f, fine, L):
    ug, uf = g.logU(s, fine), f.logU(s, fine); tf = ladd(0, uf)
    return lC(n, s) - L * s * log2(q) + L * ladd(0, ug) + (6 * tf + log2(1 - 2**(-6 * tf)) if tf > 1e-6 else uf + log2(6.0001))


def free(N, chi, rho, K):      # patterns of at most K places that read no shift: the sum of chance squared over weight
    if not chi: return 0.0
    j = np.arange(K + 1); return lse(binomial(N, chi)[:K + 1] + j * log2(chi / rho) + (N - j) * log2((1 - chi) / (1 - rho)))


def binomial(N, chi):
    k = np.arange(N + 1); return np.array([lC(N, i) for i in k]) + k * log2(chi) + (N - k) * log2(1 - chi)


def capped(N, pmf, K, rho):      # mean of rho^-j (1 - rho)^(j - N) at j = min(count, K), which rises in the count
    j = np.minimum(np.arange(N + 1), K); return lse(pmf - j * log2(rho) - (N - j) * log2(1 - rho))


def squares(L, Wy, chi, Ww, costs):      # costs: pairs (rho, log2 of the first factor) for the side of w
    made, grid = {}, []
    for ty in ((-24, -22, -20, -18, -16, -14, -12) if chi else (None,)):
        ry = min(2.0**ty, chi) if chi else 0.0
        for rw, c in costs:
            grid.append((free(256 * L, chi, ry, KY) + c, made.setdefault((0, ry), Envelope(shape(Wy)[1], None, ry, q / Wy)),
                         made.setdefault((1, rw), Envelope(shape(Ww)[1], None, rw, q / Ww))))
    return lambda s: min(0.5 * (c + term(s, g, f, False, L)) for c, g, f in grid)


RHO = [2.0**-t for t in (26, 24, 22, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5)]


def report(name, per, extra):
    gap = total(per.values()); worst = max(per, key=per.get); all_ = total([gap] + extra)
    print(f"{name}: sum {math.ceil(gap)} (s = {worst} decides, s = 256 gives {math.ceil(per[n])}), " + "".join(f"tail {math.ceil(e)}, " for e in extra)
          + "bound " + (f"2^{math.ceil(all_)}" if all_ < 0 else "empty"), flush=True)
    return all_


TY = lse(binomial(1280, NEAR / Y)[KY + 1:])


def sides(near): return (Y - NEAR, NEAR / Y) if near else (Y, 0.0)


def window(b, chip, K, near=True, name="window", tail=True):
    """chip: the chance that a place opens. K: the cap on such places in the proof."""
    W, (Wy, chi), pmf = 2**b, sides(near), binomial(1536, chip)
    g, f = Envelope(shape(Wy)[0], shape(Wy)[2], chi), Envelope(shape(W)[0], shape(W)[2], chip)
    many = squares(5, Wy, chi, W, [(r, capped(1536, pmf, K, r)) for r in {min(r, chip) for r in RHO}])
    per = {s: min(term(s, g, f, True, 5) if s <= 160 else math.inf, many(s) if s >= 24 else math.inf) for s in range(1, n + 1)}
    return report(f"{name} 2^{b}, mean places {1536 * chip:.1f}, cap {K}", per, [lse(pmf[K + 1:])] * tail + [TY] * near)


def hidden(L, T0, K=70):
    chip, Ww, kept = (16 * NEAR + 1) / q, G - NEAR, 5 - L
    g, f = Envelope(shape(Y)[0], shape(Y)[2], 0.0), Envelope(shape(Ww)[0], shape(Ww)[2], chip)
    many = squares(L, Y, 0.0, Ww, [(r, free(1536, chip, r, K)) for r in {min(r, chip) for r in RHO}])
    lost = total([lC(n, t) - 20 * kept * t + 3 * t * log2(q) for t in range(T0 + 1)])      # slots at which all kept polynomials vanish
    per = {s: min(term(s, g, f, True, L) if s <= 200 else math.inf, many(s) + lost if s >= 8 else math.inf) for s in range(1, n + 1)}
    return report(f"hidden polynomials {L}, cap {K}, factor 2^{math.ceil(lost)}", per, [lC(n, T0 + 1) - 20 * kept * (T0 + 1), lse(binomial(1536, chip)[K + 1:])])


def half(K=70):
    """One hidden polynomial and the even coefficients of another. t counts the squares of the s slots."""
    chip, Ww, lq = (16 * NEAR + 1) / q, G - NEAR, log2(q)
    lost = total([lC(n, t) - 60 * t + 3 * t * lq for t in range(4)])

    def part(s, g, f, fine):
        uf = f.logU(s, fine); tf = ladd(0, uf); w = 6 * tf + log2(1 - 2**(-6 * tf)) if tf > 1e-6 else uf + log2(6.0001)
        sets = [lC(128, t) + lC(t, s - t) + 2 * t - s - t * lq + t * log2(g.S(128 / t)) for t in range(-(-s // 2), min(s, 128) + 1)]
        return total(sets) - s * lq + ladd(0, g.logU(s, fine)) + w
    g, f, g2 = Envelope(shape(Y)[0], shape(Y)[2], 0.0), Envelope(shape(Ww)[0], shape(Ww)[2], chip), Envelope(shape(Y)[1], None, 0.0, q / Y)
    fs = [(free(1536, chip, r, K), Envelope(shape(Ww)[1], None, r, q / Ww)) for r in {min(r, chip) for r in RHO}]
    per = {s: min(part(s, g, f, True) if s <= 200 else math.inf, min(0.5 * (c + part(s, g2, f2, False)) for c, f2 in fs) + lost if s >= 8 else math.inf) for s in range(1, n + 1)}
    return report(f"one and a half hidden polynomials, cap {K}", per, [lC(n, 4) - 240, lse(binomial(1536, chip)[K + 1:])])


def one_slot(W):      # the moduli at all coefficients of one element of each orbit of an ideal of one slot
    gen = next(a for a in range(2, 99) if all(pow(a, (q - 1) // p, q) != 1 for p in (2, 3, 11, 31)))
    reps, roots = [pow(gen, i, q) for i in range((q - 1) // 512)], [pow(1753, i, q) for i in range(n)]
    x = np.array(reps, dtype=np.int64)[:, None] * np.array(roots, dtype=np.int64)[None, :] % q
    return exact(W)[np.minimum(x, q - x) - 1]


def picked(b, chip, K0, K, name="picked"):
    """K0 caps the true places, and the adversary picks K more."""
    W, (Wy, chi) = 2**b, sides(True)
    (H, cnt), top, g = shape(W)[0], shape(W)[2], Envelope(shape(Wy)[0], shape(Wy)[2], chi)
    many = squares(5, Wy, chi, W, [(r / (1 + r), -(K0 + K) * log2(r) + 1536 * log2(1 + r)) for r in RHO])
    taus, sums, M = (0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.6, 0.7, 0.8, 0.85, 0.9, 0.93, 0.95, 0.97, 0.98), {}, one_slot(W)

    def Z(lam, tau, m):
        if (lam, tau, m) not in sums: sums[lam, tau, m] = 1 + 2 * float(np.dot(cnt, ((1 - chip) * np.maximum(H**(1 - lam), tau) + chip)**m))
        return sums[lam, tau, m]

    def few(s):
        best = [math.inf] * 7      # by the number j of nonzero polynomials
        plans, d = [(0.0, 1.0, 0)], 2
        while s <= 24 and d <= 128:
            r = min(math.floor(q**(1 - s / d) / math.sqrt(d)), (q - 1) // 2) if s < d else 0
            if r >= 1: plans += [(lam, top[r - 1]**lam, -(-(n // d) // s)) for lam in (0.1, 0.2, 0.35, 0.5, 0.7)]
            d *= 2
        for tau in taus:
            for lam, beta, n0 in plans:
                z, beta2 = Z(lam, tau, n / s), ((1 - chip) * tau * beta + chip) / ((1 - chip) * tau + chip)
                u = s * log2(z) + log2(1 - z**(-s))
                for j in range(1, 7):
                    best[j] = min(best[j], j * u - K * log2(tau) - min(K, j * n0) * log2(beta) + j * n0 * log2(beta2))
            if s == 1:
                u = lse(np.log2((1 - chip) * np.maximum(M, tau) + chip).sum(axis=1)) + 9
                for j in range(1, 7): best[j] = min(best[j], j * u - K * log2(tau))
        return lC(n, s) - 5 * s * log2(q) + 5 * ladd(0, g.logU(s, True)) + total([lC(6, j) + best[j] for j in range(1, 7)])
    per = {s: min(few(s) if s <= 120 else math.inf, many(s) if s >= 24 else math.inf) for s in range(1, n + 1)}
    return report(f"{name} 2^{b}, true cap {K0}, picked {K}, s = 1 to 4 give {[math.ceil(per[s]) for s in (1, 2, 3, 4)]}", per, [lse(binomial(1536, chip)[K0 + 1:]), TY])


def toy(shifted):
    """Modulo 17 and X^2 + 1, with one row and one hidden column: the mean square of the gap against the sum of squared moduli.
    A coefficient of w shows its cell of four far values, or its value (16). The mean runs over all A, and over all shifts or none."""
    p, box, pieces = 17, range(6), [range(4 * i, 4 * i + 4) for i in range(4)] + [range(16, 17)]
    piece, mul = {x: i for i, P in enumerate(pieces) for x in P}, lambda a, y: ((a[0] * y[0] - a[1] * y[1]) % p, (a[0] * y[1] + a[1] * y[0]) % p)
    mid, pairs, gap, forms = np.array([len(P) / p for P in pieces]), [(a, b) for a in range(p) for b in range(p)], 0.0, 0.0
    hat = lambda P: np.array([abs(sum(np.exp(2j * np.pi * x * v / p) for x in P)) / len(P) for v in range(p)])
    f2, g2 = sum(m * hat(P)**2 for m, P in zip(mid, pieces)), hat(box)**2
    for a in pairs:
        w = [mul(a, (y0, y1)) for y0 in box for y1 in box]
        for b in pairs if shifted else [(0, 0)]:
            real = np.zeros((5, 5))
            for x in w: real[piece[(x[0] + b[0]) % p], piece[(x[1] + b[1]) % p]] += 1 / len(w)
            gap += float(np.sum((real / np.outer(mid, mid) - 1)**2 * np.outer(mid, mid))) / (len(pairs) if shifted else 1)
        forms += sum(f2[v[0]] * f2[v[1]] * g2[t[0]] * g2[t[1]] for v in pairs[1:] for t in [mul((a[0], -a[1]), v)])
    return gap / len(pairs), forms / len(pairs)


virtual = lambda b: (NEAR + 2**b) / G                                 # the window leaves the far values
staged = lambda b: virtual(b) + (2**b - 1) / G                        # or it holds the start of a hint
doubt = lambda b, P: P * (2**b - 1) / G                               # or the place is in doubt under a sum of P masks
cyclic = lambda b, P: 16 * (395 + 2 * P * (2**b - 1)) / q             # the public band of a sum of P masks
stopped = lambda b: 16 * (2**b - 1) / q

if __name__ == "__main__":
    print("Slots on both sides. After the norm tests the low part opens under a sum of P masks, and these open where a hint is in doubt")
    least = lambda chip: next(k for k in range(1536) if lse(binomial(1536, chip)[k + 1:]) < -215)
    r = [window(b, x, least(x), name=f"gate of {P} masks") for b, P in ((10, 2), (10, 3), (10, 5), (10, 7), (10, 9), (10, 13), (9, 9), (9, 13), (8, 9)) for x in [virtual(b) + doubt(b, P)]]
    check("masks of 10 bits give under 2^-214 with caps from 108 to 196, and of 9 bits under 2^-180", max(r[:6]) < -214 and max(r[6:8]) < -180
          and [least(virtual(10) + doubt(10, P)) for P in (2, 13)] == [108, 196])
    print("The same with hints compared in secret; and with a window that only the proof opens")
    window(10, staged(10), 100)
    check("2^13 gives under 2^-270", window(13, virtual(13), 180, name="virtual") < -270)
    print("Kept polynomials")
    check("two hidden polynomials give under 2^-190", hidden(2, 3) < -190)
    hidden(3, 6, 80)
    half(60)
    print("A cyclic window in each attempt, the masks of the true band open (views under the cap), and stopped views")
    for b, P, K in ((10, 2, 95), (10, 3, 110), (10, 9, 190), (10, 13, 235)):
        window(b, cyclic(b, P), K, name=f"band of {P} masks", tail=False)
    for b, K in ((10, 75),): window(b, stopped(b), K, near=False, name="stopped")
    print("Places that an adversary picks")
    for b, K0, K in ((10, 85, 43), (10, 85, 92), (12, 150, 100), (12, 150, 200)): picked(b, virtual(b), K0, K)
    print("Controls")
    check("on a small ring the mean square over all shifts is the sum of squares: %.4f, %.4f" % (t := toy(True)), abs(t[0] - t[1]) < 1e-9)
    check("with no shift it is not: %.4f, %.4f" % (t := toy(False)), abs(t[0] - t[1]) > 0.02)
    check("a window of 2^6 is empty", window(6, staged(6), 70) > 0)
    check("a cap of 500 is empty", window(10, cyclic(10, 40), 500, name="band of 40 masks", tail=False) > 0)
    check("one hidden polynomial is empty", hidden(1, 2) > 0)
    check("the row for 18 and 11 bits gives -266, and the row for 17 and 11 bits does not", math.ceil(SG.bound(18, 11, 100)) == -266 != math.ceil(SG.bound(17, 11, 100)))
    env = lambda W, j: np.minimum(W, j * np.sin(np.minimum(W * SG.th / j, np.pi / 2)) / SG.sth)
    g, f = np.minimum(1, (env(1048183, 1) + env(393, 3)) / Y), np.minimum(1, (env(523383, 2) + env(394, 4)) / G)
    fall = lambda a: np.maximum.accumulate(a[::-1])[::-1]
    eg, ef = Envelope(hist(g), fall(g), 0.0), Envelope(hist(f), fall(f), 0.0)
    known = total([term(s, eg, ef, True, 5) for s in range(1, n + 1)])
    check("the envelopes of exact tests give %.1f with the further splits of this script" % known, -402 < known < -395)
    sys.exit(1 if bad else 0)
