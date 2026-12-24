"""Sealed attempts with a hint gate (proofs/sealed-gate.md, Lemma 1): log2 of a bound on the mean, over a uniform A, of the
distance between the view (y + m, y near its ends, w1, w0 + m', m' near the ends of a cell) and the same view on a uniform w.

Run: python3 sealed_gate_distance.py
Rows are log2 W, log2 W' and the cap K on opened places of the low part. The last two rows are controls: a mask that is too
narrow, where the bound must be empty, and the envelopes of the proof on exact tests, whose figure is known (-395.4).
"""
import math
from math import lgamma, log, log2
import numpy as np

q, n = 8380417, 256
CORE_Y, CORE_W, Y = 2**20 - 785, 523776 - 785, 2**20      # values that pass under every shift
x = np.arange(1, (q - 1) // 2 + 1, dtype=np.float64); th = np.pi * x / q; sth = np.sin(th)
exact = lambda W: np.minimum(1.0, np.abs(np.sin(W * th)) / (W * sth) * (1 + 1e-9) + 1e-15)
falling = lambda W: np.minimum(1.0, np.sin(np.minimum(W * th, np.pi / 2)) / (W * sth) * (1 + 1e-9))   # falls in W and in x
lC = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)
def ladd(a, b):
    if a < b: a, b = b, a
    return a if b == -math.inf else a + log2(1 + 2**(b - a))
def hist(phi, step=1e-3):                                  # bins of log phi, at their upper edges
    c = np.bincount(np.floor(-np.log(phi) / step).astype(np.int64)); i = np.nonzero(c)[0]
    return np.exp(-i * step), c[i].astype(np.float64)

def clipped(W):
    """Means over the window that y + m leaves for a y in the core (W values, or fewer at the ends): of the modulus, of its
    square, and of a falling bound on the modulus."""
    whole, one, two, lo = (CORE_Y - W + 1) / CORE_Y, 0.0, 0.0, 1
    while lo < W:
        hi = min(W, max(lo + 1, int(lo * 1.25)))           # lengths lo .. hi - 1, each with chance 2 l / (CORE_Y W)
        share, f = (hi * (hi - 1) - lo * (lo - 1)) / (CORE_Y * W), falling(lo)
        one, two, lo = one + share * f, two + share * f * f, hi
    e = exact(W)
    return [np.minimum(v, 1.0) for v in (whole * e + one, whole * e * e + two, whole * falling(W) + one)]

def grow(k, e):      # log2 of (1 + 2^e)^k - 1, with no rounding of 1 + 2^e
    if e < -60: return log2(k) + e + 1e-9
    t = k * math.log1p(2.0**e) if e < 60 else k * e * log(2) + 1e-9
    return t / log(2) if t > 600 else log2(math.expm1(t))

class Envelope:                                            # phi = (1 - rho) base + rho
    def __init__(s, H, top, rho, parseval=math.inf): s.H, s.topv, s.rho, s.pars, s.seen = H, top, rho, parseval, {}
    def S(s, m):
        if m not in s.seen: s.seen[m] = 1 + 2 * float(np.dot(s.H[1], ((1 - s.rho) * s.H[0] + s.rho)**m))
        a = s.seen[m]
        return min(a, (1 - s.rho) * s.pars + s.rho * q) if m >= 1 else a
    def excess(s, m):                                      # log2 of S(m) - 1
        S = s.S(m)
        if S > 1 + 1e-6: return log2(S - 1)
        v = np.log2(s.H[1]) + m * np.log2((1 - s.rho) * s.H[0] + s.rho)
        return 1 + v.max() + log2(np.sum(2**(v - v.max())))
    def logU(s, k, fine):                                  # log2 of a bound on (sum over the ideal of k slots) - 1
        best = grow(k, s.excess(n / k))
        d = 2
        while fine and k <= 24 and d <= 128:
            r = min(math.floor(q**(1 - k / d) / math.sqrt(d)), (q - 1) // 2) if k < d else 0
            if r >= 1:
                blocks, mt = -(-(n // d) // k), (1 - s.rho) * s.topv[r - 1] + s.rho
                for lam in (0.25, 0.4, 0.5, 0.6, 0.7, 0.8, 0.875, 0.93):
                    if n * (1 - lam) / k >= 1: best = min(best, lam * blocks * log2(mt) + k * log2(s.S(n * (1 - lam) / k)))
            d *= 2
        return best
def term(s, g, f, fine):
    ug, uf = g.logU(s, fine), f.logU(s, fine); tf = ladd(0, uf)
    return lC(n, s) - 5 * s * log2(q) + 5 * ladd(0, ug) + (6 * tf + log2(1 - 2**(-6 * tf)) if tf > 1e-6 else uf + log2(6.0001))

def bound(a, b, K):
    W, Wp = 2**a, 2**b
    chi, chip = 785 / Y, 1 - 16 * (CORE_W - Wp + 1) / q
    (g1, g2, tg), f1 = clipped(W), exact(Wp)
    Hg1, Hg2, Hf1, Hf2, tf = hist(g1), hist(g2), hist(f1), hist(f1**2), falling(Wp)
    pg, pf = q * (CORE_Y + W - 1) / (CORE_Y * W), q / Wp
    k = np.arange(1537); pmf = np.array([lC(1536, i) for i in k]) + k * log2(chip) + (1536 - k) * log2(1 - chip)
    lse = lambda v: v.max() + log2(np.sum(2**(v - v.max())))
    tail = lse(pmf[K + 1:])
    few = {s: term(s, Envelope(Hg1, tg, chi), Envelope(Hf1, tf, chip), True) for s in range(1, 161)}
    grid, made = [], {}
    for ty in (-22, -20, -18, -16, -14, -12):
        for tw in (-19, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8):
            ry, rw = min(2.0**ty, chi), min(2.0**tw, chip)
            cost = 1280 * log2(chi**2 / ry + (1 - chi)**2 / (1 - ry)) + lse(pmf[:K + 1] - k[:K + 1] * log2(rw) - (1536 - k[:K + 1]) * log2(1 - rw))
            grid.append((cost, made.setdefault((0, ry), Envelope(Hg2, None, ry, pg)), made.setdefault((1, rw), Envelope(Hf2, None, rw, pf))))
    per = {}
    for s in range(1, n + 1):
        many = min(0.5 * (c + term(s, g, f, False)) for c, g, f in grid) if s >= 40 else math.inf
        per[s] = min(few.get(s, math.inf), many)
    gap = -math.inf
    for s in per: gap = ladd(gap, per[s])
    worst = max(per, key=per.get); total = ladd(gap, tail)
    print(f"W 2^{a}, W' 2^{b}, K {K}: mean places {1536 * chip:.1f}, gap {math.ceil(gap)} (s = {worst} decides, s = 256 gives {math.ceil(per[256])}), "
          f"tail {math.ceil(tail)}, bound " + (f"2^{math.ceil(total)}" if total < 0 else "empty"), flush=True)
    return gap

if __name__ == "__main__":
    import sys
    rows = [tuple(map(int, r.split(","))) for r in sys.argv[1:]] or [(18, 11, 100), (17, 11, 100), (19, 10, 85), (16, 11, 100)]
    for row in rows: bound(*row)
    env = lambda W, j: np.minimum(W, j * np.sin(np.minimum(W * th / j, np.pi / 2)) / sth)
    g, f = np.minimum(1, (env(1048183, 1) + env(393, 3)) / 2**20), np.minimum(1, (env(523383, 2) + env(394, 4)) / 523776)
    S = lambda H, m: 1 + 2 * float(np.dot(H[1], H[0]**m)); Hg, Hf, tot = hist(g), hist(f), -math.inf
    for s in range(1, n + 1):
        U = []
        for H, arr in ((Hg, g), (Hf, f)):
            v = S(H, n / s); u = s * log2(v) + log2(1 - v**(-s)) if v > 1 + 1e-12 else -math.inf
            if s <= 4:
                bb, r = [(128, 2047), (32, 1448), (11, 7508), (8, 1024)][s - 1]
                u2 = 7 * bb / 8 * log2(arr[r - 1]) + s * log2(S(H, 32 / s)); u = min(u, u2) if u > -math.inf else u2
            U.append(u)
        tf = ladd(0, U[1]); tot = ladd(tot, lC(n, s) - 5 * s * log2(q) + 5 * ladd(0, U[0]) + (6 * tf + log2(1 - 2**(-6 * tf)) if tf > 1e-6 else U[1] + log2(6.0001)))
    print("control, exact tests: %.1f" % tot)
