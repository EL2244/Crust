# The pool on cosets for tracked Moulin: how the rounding error of a fallen party is drawn.
# A party holds an integer y and a centre a in (q/P)Z, so its error e = y - a lies on the coset y + (q/P)Z.
# Part 1 compares masses of the real game and of the oblivious game on a toy. Part 2 runs a test of correlation at full size.
# Run: python3 adaptive-moulin-tracked-coset.py
from math import exp, log, log2, pi, sqrt
import numpy as np

N = lambda x, s: np.exp(-x * x / (2 * s * s)) / (s * sqrt(2 * pi))
q, P, sig = 13, 53, 2.0
L = q / P
lifts = lambda u, s: sum(N(u + q * k, s) for k in range(-4, 5))


def real(ys, es, nu):
    """Mass of all y mod q and of the errors es of the first parties, with centres uniform given their sum nu."""
    m, j = len(ys), len(es)
    one = lambda y, a: lifts(y - a, sig) / sum(N(k - a, sig) for k in range(-40, 54))
    head = np.prod([N(e, sig) / sum(N(k - (y - e), sig) for k in range(-60, 70)) for y, e in zip(ys, es)])
    rest = (nu - sum(y - e for y, e in zip(ys, es))) % q
    if m - j == 1:
        return head * one(ys[-1], rest) / P ** (m - 1)
    return head * sum(one(ys[-2], L * k) * one(ys[-1], (rest - L * k) % q) for k in range(P)) / P ** (m - 1)


def pool(ys, es, nu, sb, update=True):
    """The same mass in the oblivious game, by a sum over a grid for the pool values that are handed out and for beta."""
    m, j = len(ys), len(es)
    sg = sqrt(sig ** 2 - sb ** 2)
    n = 61 if j > 1 else 161
    bs = np.linspace(-7 * sb, 7 * sb, n)  # b = e - g
    be = np.linspace(-7 * sb * sqrt(m), 7 * sb * sqrt(m), n)
    grid = np.meshgrid(*([bs] * j + [be]), indexing="ij")
    w = N(grid[-1], sb * sqrt(m)) * (be[1] - be[0]) * (bs[1] - bs[0]) ** j
    beta, shift = grid[-1], grid[-1]
    for i in range(j):
        b, g, left = grid[i], es[i] - grid[i], sb * sqrt(m - 1 - i)
        norm = sum(N(b + L * k, sb) * N(beta - b - L * k, left) for k in range(-40, 41))
        w = w * N(g, sg) * N(b, sb) * N(beta - b, left) / norm
        shift = shift + g
        beta = beta - b if update else beta
    return float(np.sum(w * lifts(sum(ys) - nu - shift, sg * sqrt(m - j)))) / q ** (m - 1)  # unseen pool values join the width


def alone(ys, es, nu):
    """The control: each error drawn on its coset, apart from the total."""
    m = len(ys)
    return np.prod([N(e, sig) * L for e in es]) * lifts(sum(ys) - nu, sig * sqrt(m)) / q ** (m - 1)


rng = np.random.default_rng(1)
for m, j in ((2, 1), (3, 1), (3, 2)):
    rows = []
    for _ in range(6):
        ys = [int(v) for v in rng.integers(0, q, m)]
        es = [L * int(rng.integers(-12, 13)) + (y - L * round(y / L)) for y in ys[:j]]
        nu = L * int(rng.integers(0, P))
        r = real(ys, es, nu)
        rows.append([pool(ys, es, nu, 1.6 * L) / r, pool(ys, es, nu, 0.25 * L) / r, pool(ys, es, nu, 1.6 * L, False) / r, alone(ys, es, nu) / r])
    far = np.max(np.abs(np.log(np.array(rows))), axis=0)
    print("parties", m, "falls", j, "| largest |ln ratio| under 1e-6:", bool(far[0] < 1e-6), "| controls: narrow b %.0e," % far[1],
          "beta kept" + (" %.1f," % far[2] if j > 1 else " (no second fall),"), "error apart from the total %.1f" % far[3])

q, P, sx = 8380417, 240 * 8380417 * 2 ** 13 + 1, sqrt(472433829120)
sb = 5 * q / P
eps = 1 - pi ** 2 * 25 / log(2)
print("sigma_b^2 %.1e, log2 epsilon %.0f, log2 of the excess over 2^64.6 * 2816 * 127 draws %.0f, share of the least variance %.1e"
      % (sb ** 2, eps, eps + 1 + log2(97 * 2 ** 58 * 2816 * 127), sb ** 2 / (18780 ** 2 / 128)))
print("test <e, z> after one signature and one fall, fires in 500 runs: real, error apart from the total, pool")
for T, (g1, g2, F1, F2, Tc) in [(3, (3, 20, 28290, 9220, 8)), (7, (3, 20, 28290, 9220, 8)), (17, (4, 20, 64610, 10230, 32)), (67, (5, 30, 101400, 18780, 128))]:
    se = np.r_[np.full(1280, F1 / sqrt(Tc)), np.full(1536, F2 / sqrt(Tc))]
    sn = np.r_[np.full(1280, sx / 2 / g1), np.full(1536, sx / 2 / g2)]
    v = sn ** 2 + T * se ** 2
    thr, hit, d = 0.5 * np.sum(se ** 2 / v), [0, 0, 0], lambda s: rng.normal(size=2816) * s
    for _ in range(500):
        e = d(se); z = d(np.sqrt(v - se ** 2)) + e
        g = d(np.sqrt(se ** 2 - sb ** 2)); beta = d(sb * sqrt(T)); z2 = d(np.sqrt(v - se ** 2 - (T - 1) * sb ** 2)) + g + beta
        b = beta / T + d(sb * sqrt(1 - 1 / T))  # the spacing of the coset, 5e-7, does not show in this test
        for k, (x, y) in enumerate(((e, z), (d(se), z), (g + b, z2))):
            hit[k] += int(np.sum(x * y / v) > thr)
    print(T, hit)
