"""Figures and small checks of proofs/lower-bounds/pick-rounds.md: rounds against prepared values for a secret pick on a line of weights.

Run: python3 pick_rounds_bounds.py   (two to three minutes)
Rounds take each nonce as committed before its message.
Controls: an affine function must have low rank, a margin past the stated one, a further class of vectors or larger public factors must lose the triangle, too many challenges, or held ones with no common base, must leave the box,
a cover on cells of 0.1 must err inside that margin, forms with fewer values must fail, the runs of characters must end where stated, prepared constants must fail on one more sum, a half step for the point must miss the counted loss, steps that take the whole margin must err beside cells,
a test with no carry or with a known low part must show its offset, the term T_b must return the printed 2^-20.6, and misses or hits that show early must beat the formula for blocks.
"""
from fractions import Fraction as Fr
from itertools import accumulate, combinations, product
from math import ceil, comb, cosh, erf, exp, expm1, floor, log, log2, sqrt
import numpy as np
from scipy.optimize import brentq
from _pooled_levers import KEYS, variance, caps, gr, Line

ok, Q = True, 2 ** 31 - 1
GROUPS = (8, 4, 3, 3, 2, 2, 2, 2)      # the bits of a step that each multiplier adds to those it reads
rng, more = np.random.default_rng(3), np.random.default_rng(4)
X0, GRID = -0.2, log(2) / 32      # scores lie within one nat of X0; the step of a mask in the mirrored pick
grid = lambda u: np.round(np.array(u) * 4096) / 4096      # the grid of a latent
inside = lambda *scores: all(-1.2 <= np.min(x) and np.max(x) <= .8 for x in scores)
down = lambda x, d: ("%%.%df" % d) % (floor(x * 10 ** d + 1e-9) / 10 ** d)


def check(text, good):
    global ok
    ok = ok and bool(good)
    print(("ok   " if good else "FAIL ") + text)


def rank(a):
    a, r = np.array(a, dtype=np.int64) % Q, 0
    for c in range(a.shape[1]):
        rows = np.flatnonzero(a[r:, c])
        if len(rows) == 0:
            continue
        a[[r, r + rows[0]]] = a[[r + rows[0], r]]
        a[r] = a[r] * pow(int(a[r, c]), -1, Q) % Q
        a[r + 1:] = (a[r + 1:] - a[r + 1:, c:c + 1] * a[r] % Q) % Q
        r += 1
        if r == a.shape[0]:
            break
    return r


print("1. A function of one score, straight after the challenge")
pairs = list(combinations(range(16), 2))
meet = np.array([[len(set(x) & set(y)) for y in pairs] for x in pairs])
check("16 places: the square has rank %d, at least %d; a step %d; control, an affine function %d" % (rank((5 + meet) ** 2), comb(16, 2) - 17, rank(meet >= 2), rank(7 + 3 * meet)),
      min(rank((5 + meet) ** 2), rank(meet >= 2)) >= comb(16, 2) - 17 and rank(7 + 3 * meet) <= 17)
roots = np.exp(1j * np.pi * np.outer(np.arange(256), 2 * np.arange(128) + 1) / 256)


def admissible(values, tau):
    e = np.abs(values) ** 2
    return (np.sqrt(((e - tau) ** 2).mean(-1)) <= 1.05 * tau) & (e.max(-1) <= 6 * tau)


for tau, least in ((60, 19300), (49, 21500)):
    best = (0, 0)
    for _ in range(12):
        places = rng.permutation(256)
        base, free = rng.choice([-1, 1], tau - 2) @ roots[places[:tau - 2]], roots[places[tau - 2:]]
        count = sum(admissible(base + free[i] + free[i + 1:], tau).sum() for i in range(len(free) - 1))
        if count - len(free) - 2 > best[0]:
            best = (count - len(free) - 2, max(admissible(rng.choice([-1, 1], tau - 2) @ roots[places[:tau - 2]] + free[0] + free[1:], tau).sum() for _ in range(9)))
    check("tau %d: admissible pairs on one base give M of %d or more, over %d; other signs on this base serve %d more challenges" % (tau, best[0], least, best[1]), best[0] >= least and best[1] >= 127)
gaps = ((exp(.8) - exp(.55)) / 2, (exp(.55) - exp(.3)) / 2)
check("steps of 1/4 nat under the score 0.8 allow margins of %s and %s for the two senses of a zero" % (down(gaps[0], 3), down(gaps[1], 3)), min(gaps) >= .19)


def second(tau, K, *vs):
    """The margins of Lemma 1 on the grid, and whether scores, sum and coefficients fit. The latent on the base gives c_k one score and the other challenges another."""
    signs, got, good = more.choice([-1., 1.], (2, tau - 2)), [], True
    for v, (top, step) in product(vs, ((.79, -.245), (.3, .245))):
        u0, n = grid(np.linalg.lstsq(-signs, np.array([top, -.7]) + v / 2, rcond=None)[0]), grid(step) * np.arange(3)
        mine, others = (-signs @ u0 - v / 2)[:, None] + n
        got.append(abs(exp(mine[2]) - exp(mine[1])) / 2)
        good = good and inside(mine, others) and exp(mine.max()) + (K - 1) * exp(others.max()) <= K + 2 and np.abs(u0).max() < .25
    return got, good


for tau, K, v in ((60, 8, .043), (49, 128, .319)):
    got, good = second(tau, K, v)
    check("K %d, tau %d, latents on their grid: steps of 0.245 keep all scores in the range and margins of %s and %s" % (K, tau, down(got[0], 3), down(got[1], 3)), good and min(got) >= .1)

print("2. A verdict on a sum of weights, straight after the scores")


def cube(k, A):
    return np.array(list(product(range(A), repeat=k)))


def sums(tables, rows, cols):
    """S for each pair of a row and a column, from one table of weights for each challenge."""
    return sum(t[rows[:, j][:, None], cols[:, j][None, :]] for j, t in enumerate(tables))


def tables(sense, k, logs):
    """Weights and the order of Lemma 2. Sense 1: the value is nonzero if the point lies above the sum. Sense 2: it is nonzero if it does not."""
    logs, pts = np.array(logs), cube(k, len(logs))
    if sense == 1:
        return [np.exp(X0 + logs[:, None] - logs[None, :])] * k, pts[np.argsort(pts.sum(1), kind="stable")]
    return [np.exp(X0 + logs[:, None] + logs[None, :])] * k, pts[np.argsort(-np.exp(2 * logs)[pts].sum(1), kind="stable")]


def margin(sense, tabs, pts):
    """Half of the least distance between a sum under the diagonal and the sum on the diagonal of its column: the largest margin that keeps the triangle."""
    diag, least = sum(t[pts[:, j], pts[:, j]] for j, t in enumerate(tabs)), 9.
    for i in range(0, len(pts), 600):
        d = (sums(tabs, pts[i:i + 600], pts) - diag) * (1 if sense == 1 else -1)
        d[np.arange(len(pts))[None, :] >= np.arange(i, min(i + 600, len(pts)))[:, None]] = 9
        least = min(least, d.min())
    return least / 2


def levels(sense, A):
    return np.arange(A) / (A - 1) - .5 if sense == 1 else np.log(np.linspace(exp(-.5), exp(.5), A))


stated = lambda A: exp(X0) * (cosh(1 / (A - 1)) - 1)
for k, A in ((2, 7), (3, 5), (4, 4), (5, 3)):
    got = [margin(s, *tables(s, k, levels(s, A))) for s in (1, 2)]
    check("k %d, %d levels: the triangles hold up to %s and %s, stated %s, on all pairs of %d rows and columns" % (k, A, down(got[0], 4), down(got[1], 4), down(stated(A), 4), A ** k),
          min(got) >= stated(A) - 1e-12)
check("control: in the first sense the stated margin is the largest, so the triangle is lost above it", abs(margin(1, *tables(1, 4, levels(1, 4))) - stated(4)) < 1e-9)


def challenges(tau, K, j, A):
    """A candidates for each of j challenges, with the sign -1 on three places on which all others vanish, and K - j further challenges. All are admissible."""
    places, chal = more.permutation(256), []
    while len(chal) < K + j * (A - 1):
        i, c = len(chal) // A, np.zeros(256)
        own = places[3 * i:3 * i + 3] if i < j else []
        c[own] = -1
        c[more.choice(places[3 * j:], tau - len(own), replace=False)] = more.choice([-1, 1], tau - len(own))
        if admissible(c @ roots, tau):
            chal.append(c)
    return np.array(chal), places[:3 * j].reshape(j, 3)


def latent(chal, own, logs, rest, v, quiet=()):
    """The least latent that vanishes on the places quiet and gives the candidates the scores X0 + logs and the others the scores rest, for a flat Gamma, and the largest coefficient in any column."""
    u0 = np.linalg.lstsq(-chal * ~np.isin(np.arange(256), quiet), np.concatenate([np.tile(X0 + logs, len(own)), rest]) + v / 2, rcond=None)[0]
    return u0, max(np.abs(u0).max(), np.abs(u0[own]).max() + np.abs(logs).max() / 3)


def on_grid(tau, K, v, j, sense, rest, make=challenges):
    """Tables of weights for three levels on admissible challenges, with latents on their grid and levels shrunk by 0.4%; the other scores; the largest coefficient; whether the moves keep apart and all scores lie in the range."""
    chal, own, *quiet = make(tau, K, j, 3)
    logs = .996 * levels(sense, 3)
    u0, size = latent(chal, own, logs, rest, v, *quiet)
    theta, moves = -chal @ grid(u0) - v / 2, 3 * grid(logs / 3) * (1 if sense == 2 else -1)
    cross = np.array([-chal[:, e].sum(1) / 3 for e in own]).T      # what one nat on E_i does to each score
    scores = [theta[3 * i:3 * i + 3, None] + moves[None, :] for i in range(j)]
    return [np.exp(x) for x in scores], theta[3 * j:], size, np.array_equal(cross, np.concatenate([np.repeat(np.eye(j), 3, 0), np.zeros((K - j, j))])) and inside(*scores, *theta[3 * j:])


box = lambda T, v, tau: 11.3 * sqrt(T * v / tau)      # the range of a summed coefficient for a flat Gamma; the table of the batch proof ends at 11.48 deviations
for tau, K, v in ((60, 8, .043), (60, 32, .043), (49, 128, .319)):
    got, size, good = [], 0, True
    for sense in (1, 2) if K == 8 else (1,):
        tabs, rest, big, fits = on_grid(tau, K, v, 8, sense, np.full(K - 8, -1.196))
        got.append(margin(sense, tabs, tables(sense, 8, levels(sense, 3))[1]))
        size, good = max(size, big), good and fits
    check("K %d, tau %d, admissible challenges, latents on their grid: 6,561 rows keep the triangle up to %s; coefficients under %.2f, in a box of %.2f; sum at most %.1f" % (K, tau, down(min(got), 4), size + .005, box(17, v, tau), 8 * exp(.8) + (K - 8) * exp(-1.2)),
          good and min(got) >= .1 and size < .9 and 8 * exp(.8) + (K - 8) * exp(-1.2) + .1 <= K + 10)


def widest(tau, equations, j, A):
    """The largest coefficient for both senses and v = 0 and 0.32, at the best of three draws of the challenges. It is convex in v."""
    K = equations - j * (A - 1)
    return min(max(latent(*c, levels(s, A), np.full(K - j, -1.2), v)[1] for s in (1, 2) for v in (0, .32)) for c in (challenges(tau, K, j, A) for _ in range(3)))


shapes = sorted(set(product((2, 4, 5, 8), (2, 3, 4, 7))) | {(j, 3) for j in range(1, 9)} | {(7, 4), (6, 5), (5, 6), (4, 9), (3, 19), (2, 81)})
wide = [max(widest(tau, 170, j, A) for j, A in shapes) for tau in (60, 49)]
check("%d pairs of j and A at 170 equations: coefficients under %.2f at tau 60 and %.2f at tau 49; control, 230 equations give %.1f; the box is %.2f at 7 of 10 on ML-DSA-65" % (len(shapes), wide[0] + .005, wide[1] + .005, widest(60, 230, 8, 3), box(7, .054, 49)),
      max(wide) < .9 < min(widest(60, 230, 8, 3), box(7, .054, 49)))
check("K 8, j 8, three levels: coefficients under %.2f, so the step of 1/4 in round 2 is the largest" % (max(widest(tau, 24, 8, 3) for tau in (60, 49)) + .005), max(widest(tau, 24, 8, 3) for tau in (60, 49)) < .25)
got = [margin(1, *tables(1, 4, GRID * np.array([-23, 0, 23]))), margin(2, *tables(2, 8, GRID * np.array([-23, 5, 23])))]
check("masks on multiples of ln 2/32: margins of %s and %s" % (down(got[0], 4), down(got[1], 4)), min(got) >= .1)
print("     levels, margin, share of R = 18.2, M at k = 2, 4, 5, 8: " + "; ".join("%d, %s, %s%%, %s" % (A, down(stated(A), 4), down(stated(A) / .182, 3), ", ".join("{:,}".format(A ** k - 1) for k in (2, 4, 5, 8))) for A in (2, 3, 4, 7)))
print("     6,560 binds k = " + "; ".join("%d up to %s" % (k, down(stated(ceil(6561 ** (1 / k) - 1e-9)), 3 if k > 4 else 5)) for k in range(8, 1, -1)) + "; at 0.1 the count for k = 1 to 7 is " + ", ".join("{:,}".format(3 ** k - 1) for k in range(1, 8)))
far = max(((X0 + .5 * np.array(d) + .043 / 2) ** 2).sum() for d in product(range(-2, 3), repeat=8) if sum(d) >= 0) / 2 / .043 / log(2)
bits = lambda square, var: square / 2 / var / log(2)
print("     at K = 8, v = 0.043, the farthest scores on or under the diagonal lie %.0f bits out in the first sense and %.0f in the second, and a held score adds %.0f; moves of the latent lie %.0f bits out on three places for each challenge, and %.0f in round 2"
      % (far, bits(8 * (1.2 - .043 / 2) ** 2, .043), bits((1.2 - .043 / 2) ** 2, .043), bits(24 / 36, .043 / 60), bits(2 / 16, .043 / 60)))


def factors(A, eps):
    """Margins of the two senses for each j, if a weight carries a public factor over 1 - eps that reads its own row entry: the least term for a higher and for a lower entry, and the second sense by pairs of entries."""
    s, d, a = 1 / (A - 1), np.arange(1, A), np.exp(levels(2, A))
    up, low = (1 - eps) * np.exp(s * d) - 1 - s * d, (1 - eps) * np.exp(-s * d) - 1 + s * d
    pair, alone = (a[1] - a[0]) ** 2 / 2 - eps * exp(1), ((a[1] - a[0]) * a[1:] - eps * a[1:] ** 2).min() / 2
    return exp(X0) * min(up.min() + low.min(), (up + s * d).min()) / 2 * (min(up.min(), low.min()) > 0), exp(X0) * min(pair, alone)


def factors_tried(A, eps, j=4):
    """The same by all pairs of a row and a column, each at its worst factors."""
    out = []
    for sense in (1, 2):
        tabs, pts = tables(sense, j, levels(sense, A))
        t = tabs[0]
        gap = (1 - eps) * t - np.diag(t)[None, :] if sense == 1 else (1 - eps) * np.diag(t)[None, :] - t
        d = sums([gap - np.diag(np.diag(gap))] * j, pts, pts)
        out.append(d[np.tril_indices(len(pts), -1)].min() / 2)
    return out


MIRRORED = ((8, 18.2, 13, 4, 4, 6),)      # K, R (pooled_mirror_line.py), bits of a step and of its low part, circle, bits of the factor
zone_ = lambda K, R, n, low, circle: (1 + 16 / 2 ** low + 2 ** -6) * circle * R / 2 ** n / 2      # half of the zone of a step
share_ = lambda R, circle, n0: circle * R * 2 ** (n0 - 21.99)      # one less the least factor lambda
err = {x[:2]: (zone_(*x[:5]), share_(x[1], *x[4:])) for x in MIRRORED}
own_margin = {key: z + e * min(key[1], key[0] * exp(.8)) for key, (z, e) in err.items()}
def values(K, n, T=17):
    """M on one level, at steps of n bits: latent; sign, point; exp kits; steps (the mask, g multipliers and their products with the bits that each form reads); fold; release of dimension 4 + gK."""
    reads = [min(x, n - 1) for x, last in zip(accumulate(GROUPS), accumulate((0,) + GROUPS)) if last < n - 1]
    return 256 + 2 + 5 * K + (1 + len(reads) + sum(reads)) * K + (4 + K) + 2 * (2 * K + 3) + (4 + len(reads) * K) + 6 * (T + len(reads) * K + 3)


M = {x[:2]: values(x[0], x[2]) for x in MIRRORED}
check("the mirrored pick against the sums of the class: K, R, half a zone, factor, margin, M on one level with the 256 values of the latent: %s" % "; ".join("%d, %g, %.4f, 2^%.1f, %.3f, %s" % (*key, err[key][0], log2(err[key][1]), own_margin[key], "{:,}".format(M[key])) for key in err),
      own_margin[8, 18.2] < .03 and err[8, 18.2][0] < .009 and all(R >= K + 10 for K, R in err) and M[8, 18.2] - 256 == 512)
eps = err[8, 18.2][1]
check("public factors over 1 - 2^%.1f: margins of %s and %s at 7 levels and %s and %s at 6, for each j; all pairs at j = 4 give %s and %s at 7; control, factors over 1 - 2^-8.6 give %s"
      % (log2(eps), *(down(x, 4) for x in factors(7, eps) + factors(6, eps) + tuple(factors_tried(7, eps))), down(min(factors_tried(7, 2 ** -8.6)), 4)),
      min(factors(7, eps)) >= .0098 and min(factors(6, eps)) >= .009 and all(x >= y - 1e-12 for x, y in zip(factors_tried(7, eps), factors(7, eps))) and min(factors_tried(7, 2 ** -8.6)) < .009)
KEPT = ((2, 2, 3), (1, 3, 3), (1, 4, 2), (0, 4, 3), (0, 5, 2), (0, 6, 1), (0, 7, 0))      # how often the levels 0, 1, 2 occur


def passes(tabs, a, kept):
    """The number of vectors, the least and the largest height of the point over S_7 under the diagonal, and the largest S_7."""
    pts = np.array([x for x in cube(7, 3) if tuple(np.bincount(x, minlength=3)) in kept])
    pts = pts[np.argsort(-np.round((a[pts] ** 2).sum(1), 9), kind="stable")]
    s = sums(tabs, pts, pts)
    d = (np.diag(s)[None, :] - .1 - s)[np.tril_indices(len(pts), -1)]
    return len(pts), d.min(), d.max(), s.max()


for name, logs in (("even levels", levels(2, 3)), ("masks on the grid", GRID * np.array([-23, 5, 23]))):
    n, low, high, top = passes(tables(2, 7, logs)[0], np.exp(logs), KEPT)
    worse = passes(tables(2, 7, logs)[0], np.exp(logs), KEPT + ((2, 3, 2),))
    check("a cover on a pass at k = 8 in round 3, %s: %d rows, the point %s to %.2f above S_7 under the diagonal, so %s values at T = 4, %s at T = 5 and %s at T = 17; control, a further class reaches %.2f" % (name, n, down(low, 2), high + .005, *("{:,}".format(3 * T * n) for T in (4, 5, 17)), worse[2]),
          n == 519 and .1 <= low and high <= exp(.8) - .1 < worse[2] and top + exp(.8) <= 18 and 12 * n < 6560 <= 15 * n)
for tau, K, v in ((60, 8, .043), (49, 8, .054), (60, 128, .043), (49, 128, .319)):
    tabs, rest, size, fits = on_grid(tau, K, v, 7, 2, np.concatenate([[.796], np.full(K - 8, -1.196)]))
    n, low, high, top = passes(tabs, np.exp(levels(2, 3)), KEPT)
    check("the same at K %d, tau %d, on admissible challenges and latents on their grid: %s to %.2f under a weight of %s; coefficients under %.2f; sum at most %.1f" % (K, tau, down(low, 2), high + .005, down(exp(rest[0]), 2), size + .005, top + np.exp(rest).sum() + .05),
          fits and .1 <= low and high <= exp(rest[0]) - .1 and size < (.25 if K == 8 else .9) and top + np.exp(rest).sum() <= K + 10)
th, u, rho = more.uniform(-1.2, .8, 400000), more.uniform(0, 3, 400000), more.uniform(0, 8, 400000)
d = u - np.exp(th)
cells = (np.floor((d + rho) % 8 / .1) - np.floor(rho / .1)) % 80      # the opened value of round 3 and the one-hot cell of its mask
wrong = ((cells >= 1) & (cells <= 40)) != (d > 0)
check("a cover under keys of the pool at K = 1, R = 3: M = %d with the latent, under 510; no error off a margin of 0.1; control, %d errors off 0.05" % (256 + 1 + 2 + 1 + 1 + 79, wrong[np.abs(d) >= .05].sum()), not wrong[np.abs(d) >= .1].any() and wrong[np.abs(d) >= .05].any())
places_ = lambda width, eta: 1 + int(width / 2 / eta)
print("     places after masked values: " + "; ".join("%d on a range of %.2f at %.3f, so %s values at T = 17" % (places_(w, m), w, m, "{:,}".format(51 * places_(w, m))) for w, m in ((exp(.8) - exp(-1.2), .1), (exp(.8) - exp(-1.2), .009), (7.4, .009))))


def shared(tau, K, j, A):
    """As challenges, but the last K - 8 share one base and take their pairs on 17 places, where the latent is to vanish."""
    chal, own = challenges(tau, 8, j, A)
    while True:
        free, held = more.permutation(np.setdiff1d(np.arange(256), own)), np.zeros((136, 256))
        held[:, free[17:15 + tau]] = more.choice([-1, 1], tau - 2)
        held[np.arange(136)[:, None], list(combinations(free[:17], 2))] = 1
        held = held[admissible(held @ roots, tau)]
        if len(held) >= K - 8:
            return np.concatenate([chal, held[:K - 8]]), own, free[:17]


least_box = lambda T: box(T, 60 * T * 4096 / 2 ** 27, 60)      # v = tau T m, and the relation takes a mean m of Gamma of 4,096 steps of 2^-27 or more
for tau in (60, 49):      # sizes are convex in v, so one draw of the challenges at v = 0 and 1 covers all v between
    eight, seven, apart, (got, good) = shared(tau, 128, 8, 3), shared(tau, 128, 7, 3), challenges(tau, 128, 8, 3), second(tau, 128, 0, 1)
    for v in (0, 1):
        both = [on_grid(tau, 128, v, 8, sense, np.full(120, -1.196), lambda *_: eight) for sense in (1, 2)]
        least = min(margin(sense, x[0], tables(sense, 8, levels(sense, 3))[1]) for sense, x in zip((1, 2), both))
        tabs, rest, size, fits = on_grid(tau, 128, v, 7, 2, np.concatenate([[.796], np.full(120, -1.196)]), lambda *_: seven)
        n, low, high, top = passes(tabs, np.exp(levels(2, 3)), KEPT)
        size, worse = max(size, both[0][2], both[1][2]), latent(*apart, levels(1, 3), np.full(120, -1.2), v)[1]
        check("K 128, tau %d, v %d, held challenges on one base: coefficients under %.2f; margins of %s in round 2 and %s in round 3; a cover with the point %s to %.2f above S_7, under a weight of %s; control, supports of their own take %s, over 1/4"
              % (tau, v, size + .005, down(min(got), 3), down(least, 4), down(low, 2), high + .005, down(exp(rest[0]), 2), down(worse, 2)),
              size < .25 < worse and good and fits and both[0][3] and both[1][3] and min(least, *got) >= .1 and n == 519 and .1 <= low and high <= exp(rest[0]) - .1 and top + np.exp(rest).sum() <= 138)
check("the relation allows %s or more at T = 5, over 1/4; control, %s at T = 4" % (down(least_box(5), 3), down(least_box(4), 4)), least_box(4) < .25 < .31 <= least_box(5))


def shown(arc, draws=40000):
    """Public verdicts on single scores in round 3: arcs of the masks show W_2 to W_8, and one test on eight bits for each level g shows the point less W_1. Returns the values and the largest distance at which a named verdict is wrong."""
    J, g, cell, worst = ceil(2.1 / arc) + 1, np.arange(0, 15.72, .04), 4.5 / 256, 0
    for it in range(draws):
        th = rng.uniform(-1.2, .8, 8) if it % 2 else np.clip(rng.normal(rng.uniform(-1, 1.2), .3, 8), -1.2, .8)
        s = np.cumsum(np.exp(th))
        u = s[rng.integers(8)] + rng.uniform(-.3, .3)
        m, rho = rng.uniform(0, arc * J, 8), rng.uniform(0, 4.5, len(g))
        y = (th + 1.25 + m) % (arc * J)
        seen = np.exp((np.floor(y / arc) - np.floor(m / arc)) % J * arc + y % arc - arc / 2 - 1.25)
        v = (th[0] - np.log(np.clip(u - g, exp(-1.3), exp(.9))) + cell / 2 + rho) % 4.5
        d = (np.floor(v / cell) - np.floor(rho / cell)) % 256
        says = (d >= 1) & (d <= 128)
        rest = g[np.argmax(says)] - .02 if says.any() else 99
        worst = max(worst, np.abs(u - s)[(rest > np.cumsum(seen) - seen[0]) != (u > s)].max(initial=0))
    return 256 + 10 * len(g) + 7 * (J + 1), worst


a, b, bound = shown(.007), shown(.07, 4000), 7 * exp(.8) * expm1(.0035) + exp(.8) * expm1(4.5 / 512) + .02
check("without (C3) and (C6): %d values, 393 of the tests by characters, show all eight verdicts in round 3, wrong only within %.3f in draws and %.3f by a sum; control, arcs ten times as long err at %.3f" % (*a, bound, b[1]), a[0] < 6560 and len(np.arange(0, 15.72, .04)) == 393 and a[1] < bound < .1 < b[1])

print("3. Values of a form that decides b > tau")
F = [0, 1]
while len(F) < 30:
    F.append(F[-1] + F[-2])
for n, top in ((2, 8), (3, 12), (4, 14)):
    tau = sum(1 << j for j in range(1, n, 2))
    least = 10 ** 9
    for mod in range(2, top + 1):
        for w in product(range(mod), repeat=n):
            seen = {}
            if all(seen.setdefault(sum(w[j] for j in range(n) if b >> j & 1) % mod, b > tau) == (b > tau) for b in range(1 << n)):
                least = min(least, len(seen))
    check("%d bits, all weights modulo 2 to %d: the least number of values is %d, F(n + 2) = %d" % (n, top, least, F[n + 2]), least == F[n + 2])
family = max(n for n in range(2, 25) for k in range(n) if 2 ** k * F[n - k + 2] <= 72 * (k + 1))
crude = max(n for n in range(2, 25) if F[n + 2] <= 72 * (n + 1))
check("a count at 72 bits: %d inputs with free top weights over a run, %d at most in any form; six inputs take the printed 21 values" % (family, crude), (family, crude, F[8]) == (10, 14, 21))



def prime(n):
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    return all(pow(a, d, n) == 1 or any(pow(a, d << i, n) == n - 1 for i in range(r)) for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41))      # a proof of primality under 2^81


def run(P, step):
    """How far the character of step n + 1 is the sign of n + 1/2, upward and downward."""
    up = next(n for n in range(999) if pow(step * n + 1, (P - 1) // 2, P) != 1)
    return up, next(n for n in range(999) if pow(step * (-n - 1) + 1, (P - 1) // 2, P) == 1)


P1, P2, P0 = 2893229830820541530111, 3974051431264376750081, 524243 * 2 ** 53 + 1
check("chosen primes of %d and %d bits, -1 and 1 modulo 2^15: the character of 2n + 1 is the sign on %d + %d values, that of 4n + 1 on %d + %d; control, %d + %d at the prime of the pick" % (P1.bit_length(), P2.bit_length(), *run(P1, 2), *run(P2, 4), *run(P0, 4)),
      prime(P1) and prime(P2) and (P1 % 2 ** 15, P2 % 2 ** 15) == (2 ** 15 - 1, 1) and min(run(P1, 2)) >= 111 and sum(run(P2, 4)) == 114 and sum(run(P0, 4)) < 9)
p = 65521
square = np.zeros(p, dtype=bool)
square[np.arange(1, p, dtype=np.int64) ** 2 % p] = True
edge = np.flatnonzero(square[1:-1] != square[2:]) + 2      # the places where the character changes
one = 2 * np.minimum(np.diff(edge)[:-1], np.diff(edge)[1:]).max()
parity = square[2909:2953] ^ square[8190:8234] ^ square[8820:8864]
check("the prime 65,521: one character is a sign on %d values at most, and a parity of three on 44" % one, one == 18 and len(set(parity[:22])) == len(set(parity[22:])) == 1 and parity[0] != parity[22])
runs, other = np.diff(edge), int(np.argmin(square[1:])) + 1      # other is a non-square


def constants(N):
    """For each threshold m from 0 to N a constant a and a multiplier t such that t (a - n) is a square just if n < m, on the sums n under N. None if some threshold has none."""
    at = [np.flatnonzero((runs[:-1] >= N - m) & (runs[1:] >= m)) for m in range(N + 1)]
    return [(int(edge[i[0] + 1]) + m - 1, 1 if square[edge[i[0] + 1]] else other) for m, i in enumerate(at)] if all(len(i) for i in at) else None


check("the same prime: a constant and the class of a multiplier that read the point serve each threshold on 16 sums, a circle of 32; control, not on 17, and one fixed constant serves %d" % (one // 2),
      all((pow(t * (a - n), (p - 1) // 2, p) == 1) == (n < m) for m, (a, t) in enumerate(constants(16)) for n in range(16)) and constants(17) is None and one // 2 < 16)
R, cell, unit, draws = 18.4, 4.5 / 128, 2 * 18.4 / 222, 200000
th = np.concatenate([rng.normal(-.02, .207, (draws // 2, 8)), rng.uniform(-1.2, .8, (draws // 2, 8))])
m, u = rng.uniform(0, 4.5, th.shape), rng.uniform(0, R, draws)
y = (th + 2.3 + m) % 4.5
level = np.ceil(np.exp((np.floor(y / cell) - np.floor(m / cell)) % 128 * cell + y % cell - 2.3) / unit).sum(1)      # each weight rounded up, from the one-hot cell of its mask
n, total = (np.floor(u / unit) - level).astype(int), np.exp(th).sum(1)
sign = {i: pow((2 * i + 1) * 1234567891 ** 2, (P1 - 1) // 2, P1) == 1 for i in range(-130, 130)}      # the multiplier is a square
above, fits = np.array([sign[i] for i in n]), n >= -111
lost = (level * unit - total)[:draws // 2].mean() / R      # the test says 'above' just if u >= level * unit, so the point loses nothing
counted = (~above & (u > total))[:draws // 2].mean()
check("one character at the first prime after masked scores: %d values, no wrong 'above' in %d draws, a mean loss of %.1f%% of R (%.1f%% counted; control, a half step for the point would give %.1f%%), wrong 'not above' up to %.1f past the sum" % (8 * 128 + 8 + 2, fits.sum(), 100 * lost, 100 * counted, 100 * (lost + unit / 2 / R), (u - total)[fits & ~above].max()),
      not (above & fits & (u <= total)).any() and fits.mean() > .99 and (above == (n >= 0))[fits].all() and abs(counted - lost) < .002 < lost + unit / 2 / R - counted)
steps = (160, ceil(8 * 18.2 / .1 - 1e-9), ceil(8 * 18.2 / .009))      # eight weights err by half a step of 2R / steps each
print("     one level per challenge: values on the circle 2R at K = 8, R = 18.2: %d at a mean loss of 5%%, %s at a margin of 0.1, %s at 0.009; tests under H %s" % (8 / .05, "{:,}".format(steps[1]), "{:,}".format(steps[2]), ", ".join("%d" % ceil(x / 72) for x in steps)))
reach = lambda steps, cell=0: 8 * (ceil(exp(.8 + cell) * steps / 36.4) - ceil(exp(-1.2) * steps / 36.4)) + 1      # the values of a sum of eight levels on the scores of (C4)
check("constants from the point read the range of the sum at these steps: %s values, so %s tests under H; %d values on 256 cells of a mask; control, %d on 128 cells, over 72"
      % (", ".join("{:,}".format(reach(x)) for x in steps), ", ".join("%d" % ceil(reach(x) / 72) for x in steps), reach(160, 4.5 / 256), reach(160, 4.5 / 128)),
      [ceil(reach(x) / 72) for x in steps] == [1, 9, 96] and reach(160, 4.5 / 256) <= 72 < reach(160, 4.5 / 128))


def order(vc, b2, level=-64):
    """The longest cell at which zones out of order cost under 2^-64 a pass: gaps d uniform on [0, cell/2], and views with W^c under 0.8 d."""
    def err(cell):
        d, z = (np.arange(200) + .5) * cell / 400, np.linspace(-16, 0, 3201)
        W = np.exp(sqrt(vc) * z - vc / 2)
        return ((W < .8 * d[:, None]) * d[:, None] ** 2 / (W + d[:, None] / 2) * np.exp(-z * z / 2) * .005 / sqrt(2 * np.pi)).sum(1).mean() * .035 * b2
    return brentq(lambda c: log2(err(c) + 1e-300) - level, 1e-4, 2)


print("4. A known offset")
for name, f, s, K, R, cap in (("87 narrower, 17 of 25", 105000, 23000, 8, 18, 7.4), ("87 narrower, 17 of 25", 105000, 23000, 16, 29, 7.4), ("87, 17 of 25", 105000, 24000, 32, 67, 18), ("65, 17 of 25", 132500, 28500, 128, 560, 286)):
    fmt, widths, var, rests, _, t = KEYS[name]
    w = [x / 1000 for x in widths]
    a, b = (130, 27) if fmt.name == "65" else (110, 24.5)
    l = np.array([fmt.l * w[0] ** 2 / a ** 2, (fmt.k - 1) * w[1] ** 2 / b ** 2, w[1] ** 2 / 45 ** 2])
    top = np.interp(-np.log10(0.01 / rests), range(1, 11), caps((fmt.l, fmt.k - 1, 1), tuple(l / l.sum()), 0.0))
    raw = variance(fmt, widths, var, rests, f, s, t)
    b2 = raw / (t * var * top * 1.005) * (1 - float(Line(gr.Row(fmt, widths, t, 25, t, f, s, 0, 0, 0, 11), 45000).row.omega2))
    v = max(raw, 0.0025 * t)
    x, cell = 2 ** -31 / sqrt(b2), 2 ** -32 * sqrt(48 / b2)

    def loss(bits):
        tb = 1.12 * 2 ** 68 * K * R * 4. ** (1 - bits) * max(expm1(1.42 * v * h / t) * exp(1.44 * v * (t - h) / t + .034) for h in range(1, 10))
        X = (2 ** (32 - 42.2) + sqrt(tb)) ** 2 + 360 * 2 ** 68 * K / R * 2. ** -98
        best = min(2 ** 13, sqrt(192 * log(2) / .51 / X))
        return tb, .51 * best * X / log(2) + 192 / best
    floor_ = 13 if fmt.name == "87" else 16      # the abort on W^c, which Lemma 8 of the pick needs for a share under 2^-22
    share = lambda bits: log2(1.5 * R / .96) + 1 - bits + floor_
    print("     %s, K %d, R %d: v %.3f, b %.3f; offset under 2^%.1f, cell under 2^-%s, 2^%s verdicts on the range %g, %s signs on 2R over 16 known low inputs; with a secret sign %s bits on 2R; with an abort at 2^-%d the proof loses %s bit at 49, 45, 44, 43 bits"
          % (name, K, R, v, sqrt(b2), log2(x), down(-log2(cell), 1), down(log2(cap / cell), 1), cap, down(log2(8 * R / cell), 1), down(log2(2 * R / order(v * 16 / 17, b2)), 1), floor_,
             ", ".join("%.2f" % loss(n)[1] if share(n) < -22 else "outside the lemma" for n in (49, 45, 44, 43))))
    if fmt.name == "87":
        tail = (13 * log(2) - .72 * v) ** 2 / (2 * 1.44 * v) / log(2)
        check("W^c falls under 2^-13 with a chance under 2^-%d; control, at 2^-16 the share at 43 bits passes 2^-22" % tail, tail > 190 and share(43) + 3 > -22)
    if K == 32:
        check("control: T_b is 2^%.1f, printed 2^-20.6" % log2(loss(49)[0]), abs(log2(loss(49)[0]) + 20.6) < .1)
z = rng.standard_normal((2, 2000000))
m0, sg, eps = .04, .03, 1e-3
r = lambda sign: np.exp(m0 * z[0] + sign * sg * z[1] - (m0 * m0 + sg * sg) / 2)
h2 = ((np.sqrt(1 + eps * r(1)) - np.sqrt(1 + eps * r(-1))) ** 2).mean() / 4
check("two keys, by sampling: error %.3g against eps^2 b^2 / 4 = %.3g" % (h2, eps ** 2 * sg ** 2 / 4), .98 < h2 / (eps ** 2 * sg ** 2 / 4) < 1.02)

phi = lambda t: (1 + erf(t / sqrt(2))) / 2
least = min((4 * phi(t) - 2) / t for t in np.linspace(.001, .1, 100))
check("constants: 4 Phi(b) - 2 is %.4f b or more, so %.4f; a quarter of it is %.4f, over 0.035; 4 (1 + 5/2^10) = %.4f" % (least, least ** 2 / 16, least ** 2 / 64, 4 * (1 + 5 / 1024)), least >= 1.593 and least ** 2 / 16 >= .158 and least ** 2 / 64 >= .035 and 4 * (1 + 5 / 1024) < 4.02)
g = rng.standard_normal(4000000)
cell, vc = order(4., .001, -20), 4.
d, W = rng.uniform(0, cell / 2, len(g)), np.exp(2 * g - 2)
sampled = log2(.035 * .001 * ((W < .8 * d) * d ** 2 / (W + d / 2)).mean())
check("the cell of Lemma 8 at a large variance, by sampling: the error is 2^%.1f for 2^-20" % sampled, abs(sampled + 20) < .1)

print("5. A carry with the chance of the opened low part, on a circle of 16 cells of 16 points")
C, L, G = 256, 16, 4


def mass(W, v, carry, known=0, own=False):
    """The measure of offsets o in [0, 96) that pass, given the opened v. known: a low input of the cheaters under the mask. own: the one-hot reads the low bits of o."""
    p, total = [(v % L) >> (G - 1 - g) & 1 for g in range(G)], Fr(0)
    for o in range(96):
        rho = (v - (W - o - 1) - known) % C       # the point o stands for the cell [o, o + 1), so o passes the exact test if W - o - 1 >= 0
        j = (v // L - rho // L) % 16
        lead = next((g for g in range(G) if (o % L) >> (G - 1 - g) & 1), None)
        chance = (0 if lead is None else p[lead]) if own else sum(Fr(p[g], 2 ** (g + 1)) for g in range(G))
        total += 1 if 1 <= j < 8 else (chance + Fr(1, L)) * carry if j == 0 and not own else (chance if lead is not None else 1) * carry if j == 0 else 0
    return total


span = range(2 * L, 96 - 2 * L)
check("with the carry the mass is W for each W and v, also when the one-hot reads the low bits of the offset", all(mass(W, v, 1, own=own) == W for W in span for v in range(C) for own in (False, True)))
check("control: with no carry it is W less a known offset of up to a cell", {W - mass(W, v, 0) for W in span for v in range(C)} == set(range(1, L + 1)))
check("control: a low input that the cheaters know shifts it by that input", all(mass(W, v, 1, known=5) == W + 5 for W in span[:20] for v in range(C)))
check("control: within two cells of an end the mass can differ from W", any(mass(W, v, 1) != W for W in range(L) for v in range(C)))


def zone(W, v0, v1, s0, s1, signs, on_value=True):
    """The measure of points between two ends at the distance W, each tested on the cell of its mask, averaged over a secret sign. Points are half-integers, so nothing ties."""
    total = Fr(0)
    for sign in signs:
        def above(d2, v, s):      # d2 is twice the distance; the mask is 16 cells of 32 half-steps plus the cheaters' input s
            seen = v if on_value else sign * v
            rho = (seen - sign * d2 - L - s) % (2 * C)
            return ((seen % (2 * C)) // (2 * L) - rho // (2 * L)) % 16 in range(1, 9) if sign == 1 else ((seen % (2 * C)) // (2 * L) - rho // (2 * L)) % 16 not in range(1, 9)
        total += Fr(sum(above(2 * u + 1, v0, s0) and not above(2 * (u - W) + 1, v1, s1) for u in range(-40, 100)), len(signs))
    return total


views = [(2 * int(a), 2 * int(b), 2 * int(c), 2 * int(d)) for a, b, c, d in zip(rng.integers(0, C, 60), rng.integers(0, C, 60), rng.integers(0, L, 60), rng.integers(0, L, 60))]
check("a secret sign on the value: the zone has the mass W for each W over two cells, each view and each input of the cheaters", all(zone(W, *x, (1, -1)) == W for W in range(2 * L, 60, 3) for x in views))
check("control: with a public sign it does not; with the sign on the mask alone it does not; under one cell some views have more than W",
      any(zone(40, *x, (1,)) != 40 for x in views) and any(zone(40, *x, (1, -1), False) != 40 for x in views) and any(zone(5, *x, (1, -1)) > 5 for x in views) and all(zone(5, *x, (1, -1)) >= 5 for x in views))

print("6. Nonces for a mean of rounds")


def hull(h, path, mean, miss=4):
    """The least mean of nonces at this mean of rounds, on the lower hull of the points for n side by side."""
    pts = [(miss / (1 - (1 - h) ** n) + path - miss, n / (1 - (1 - h) ** n)) for n in range(1, 40)]
    if mean >= pts[0][0]:
        return pts[0][1]
    best = [y0 + (y1 - y0) * (x0 - mean) / (x0 - x1) for (x0, y0), (x1, y1) in combinations(pts, 2) if x1 <= mean <= x0]
    return min(best) if best else float("inf")


def searched(h, mu, miss=4):
    """The best value of nonces + mu rounds over all schedules with up to three reveals in each of the first six rounds, where a miss shows after the given rounds, and the best value for blocks."""
    stat = min((n + 4 * mu) / (1 - (1 - h) ** n) for n in range(1, 40))
    best = float("inf")
    for plan in product(range(4), repeat=6):
        starts = [t + 1 for t, n in enumerate(plan) for _ in range(n)]
        if plan[0]:
            nonces = sum((1 - h) ** sum(n for t, n in enumerate(plan) if t + 1 + miss <= s) for s in starts)
            done = sum((1 - h) ** i * h * (s + 3) for i, s in enumerate(starts))
            best = min(best, nonces + mu * done + (1 - h) ** len(starts) * (mu * (starts[-1] + 3) + stat))
    return best, stat


cases = list(product((.43, .54), (.2, .5, 1)))
check("the best staggered schedule equals the best block; control, misses that show after two rounds beat it", all(abs(a - b) < 1e-9 for a, b in (searched(*x) for x in cases)) and all(a < b - .01 for a, b in (searched(*x, miss=2) for x in cases)))
ROWS = (("87 narrower", 8, 18.2, .981), ("87 narrower", 16, 29.3, .981), ("87 narrower", 32, 49.4, .968), ("87 narrow", 16, 40.6, .98), ("87 narrow", 32, 61.6, .97), ("65", 128, 538, .79))      # pooled_mirror_line.py, pooled_levers_hints.py; the last row has an envelope
for name, K, R, p in ROWS:
    h, (rows, cols) = K * p / R, (6, 5) if name == "65" else (8, 7)
    n5 = hull(h, 5, 10)
    print("     %s, K %d, hit %.2f: %s; path 9 with blocks of three rounds %s" % (name, K, h, "; ".join("path %d: %s" % (path, ", ".join(down(hull(h, path, m), 1) for m in (10, 8, 7) if m > path)) for path in (5, 7, 8, 9)), down(hull(h, 9, 10, 3), 1)))
    print("       ten rounds, path 5: cells, response and seeds %.1f kB sent, %.1f received; three openings a challenge %.1f; a round off the path gains %s nonces"
          % ((n5 * (96 + 352 * rows) + 640 * cols + 459) / 1e3, n5 * (102 + 352 * rows + 32 * 17) / 1e3, n5 * K * 27 / 1e3, ", ".join("%.2f" % (hull(h, q + 1, 10) - hull(h, q, 10)) for q in (5, 6, 7, 8))))


def early(h, q, mu, N):
    """The least mean of nonces + mu (rounds - path) over all schedules with up to N reveals a round, if a share q of the hits shows after three rounds and all else after four. A state holds the reveals of the last three rounds."""
    n, V = np.arange(N + 1), np.zeros((N + 1,) * 3)
    m = (1 - h) ** n
    now = n[:, None, None, None] * (1 - q * h) ** n + mu * np.einsum("i,j,k,l", m, m, m, m)
    while True:
        W = (now + m * V[..., None]).min(0)
        if np.abs(W - V).max() < 1e-12:
            return W[0, 0, 0]
        V = W


def under(h, q, N):
    """How far schedules can lie under the hull at the means of Table 3, at most: the best of the bounds from its own slope and from a grid of slopes."""
    out = []
    for s in (5, 3, 2, 1):
        own = (hull(h, 5, 5 + s - 1e-6) - hull(h, 5, 5 + s)) / 1e-6
        gap = hull(h, 5, 5 + s) - (early(h, q, own, N) - own * s if own > 1e-6 else 1 / h)
        out.append(gap if gap < 1e-6 else min(gap, *(hull(h, 5, 5 + s) - early(h, q, mu, N) + mu * s for mu in np.geomspace(.02, 2, 40))))
    return max(out)


gaps = [[under(K * p / R, share / K, 10 if K == 128 else 6) for _, K, R, p in ROWS] for share in (0, 7)]
h = 8 * .981 / 18.2
check("all schedules with up to 6 reveals a round (10 at K 128), by iteration on states: none lies under the hull on the six rows; if hits under S_7 show after three rounds, five rows stand and the first falls by %.2f at most; control, one reveal each three rounds then takes %.2f rounds and %.3f nonces, under the hull's %.3f"
      % (gaps[1][0] + .005, 3 / h + 2, 1 / h + 1 / 8, hull(h, 5, 3 / h + 2)), max(gaps[0] + gaps[1][1:]) < 1e-5 < gaps[1][0] < .1 and 1 / h + 1 / 8 < hull(h, 5, 3 / h + 2) - .1)
check("control: one nonce at a time returns 1.9 nonces at K 16", abs(hull(16 * .98 / 29.5, 5, 99) - 1.9) < .05)

print("7. Roads under five rounds, 87 narrower, K 8, per nonce, at 1.53 B for a value with its MAC (three hidden pairs) and 0.51 B in a cover")
h, front = 8 * .981 / 18.2, dict(exps=8 * 583, point=505, steps=8 * 808, fold=1158, release=3916)      # Table 1 of the mirrored pick
print("     the mirrored front %.1f kB, its exp kits, steps and fold %.1f; cells and latent %.1f; one response %d B, with seeds %d; eight %.0f and %.0f kB; with cells and latent, times %.1f nonces, %.0f kB in %.1f rounds"
      % (sum(front.values()) / 1e3, (front["exps"] + front["steps"] + front["fold"]) / 1e3, (2912 + 6917) / 1e3, 4480, 4480 + 459, 8 * 4.48, 8 * 4.939, 1 / h, (8 * 4.939 + 9.829) / h, 4 / h))

def worst(n, cells):
    """The largest error of a sum of eight levels near the score 0.8, at n steps on the circle and with the score read at the middle of the cell of its mask: by a bound, and in draws."""
    draw, c, step = np.random.default_rng(5), 4.5 / cells, 36.4 / n
    th, m = draw.uniform(.79, .8, (1000000, 8)), draw.uniform(0, 4.5, (1000000, 8))
    return 8 * (step / 2 + exp(.8) * expm1(c / 2)), np.abs(np.round(np.exp(th + m % c - c / 2) / step).sum(1) * step - np.exp(th).sum(1)).max()


split = lambda n: ceil(2.25 / np.log1p((.009 - 8 * 18.2 / n) / 8 / exp(.8)))      # the cells that take what the steps leave of the margin
fine = min((ceil(reach(n, 2.25 / split(n)) / 72) * 8 * split(n), n) for n in range(steps[2] + 10, 90000))
tests, cells = ceil(reach(fine[1], 2.25 / split(fine[1])) / 72), split(fine[1])
check("tests for S_8 at 0.009 after masked scores, the least count under this bound: %d tests at %s steps on %s cells err by %.4f at most (%.4f in draws); control, %s steps on cells of 0.001 nat err by %.4f in draws"
      % (tests, "{:,}".format(fine[1]), "{:,}".format(cells), *worst(fine[1], cells), "{:,}".format(steps[2]), worst(steps[2], 4500)[1]), worst(fine[1], cells)[1] <= worst(fine[1], cells)[0] <= .009 < worst(steps[2], 4500)[1])
for name, values, each in (("plain verdicts at 0.1", 6560, 1.53), ("plain verdicts at 0.009", 7 ** 8 - 1, 1.53), ("a cover in round 3", 51 * 519, .51), ("a cover in round 4 at 0.1", 510, .51), ("the same at 0.009 on 7.4", 21012, .51), ("eight covers in round 4 at 0.1", 8 * 510, .51), ("the same at 0.009 on 7.4", 8 * 21012, .51),
                           ("one character for each boundary, 128 cells", 36 * 128 + 16, 1.53), ("three tests for each boundary, 64 cells", 3 * (36 * 64 + 16), 1.53), ("one character for each boundary, constants from the point, 256 cells", 36 * 256 + 16, 1.53), ("%d tests for S_8 on %s cells" % (tests, "{:,}".format(cells)), fine[0], 1.53), ("shuffled zero tests for S_8, 80 tests on 64 cells", 80 * 8 * 64, 1.53)):
    print("     %s: %s values, %.1f kB" % (name, "{:,}".format(values), values * each / 1e3))
print("     plain verdicts up to S_7 in round 3 and one cover in round 4: %s values, %.1f kB, and %.1f kB for responses on misses" % ("{:,}".format(3 ** 7 - 1 + 510), ((3 ** 7 - 1) * 1.53 + 510 * .51) / 1e3, (1 - h) * 4.939))
print("     mean loss of R with weights rounded up: " + ", ".join("%.1f%% at %d steps and %d cells" % (100 * (8 * 18.2 / n + 8 * 2.25 / cells) / 18.2, n, cells) for n, cells in ((222, 128), (216, 64), (160, 64), (160, 256))))
for path, miss in ((5, 4), (4, 4), (4, 3), (3, 3)):
    print("     pass %d, miss %d: rounds %s for 1, 2, 3 side by side; nonces at a mean of 6.9 rounds %.2f, of 9 rounds %.2f" % (path, miss, ", ".join("%.1f" % (miss / (1 - (1 - h) ** n) + path - miss) for n in (1, 2, 3)), hull(h, path, 6.9, miss), hull(h, path, 9, miss)))
print("     a garbled row with 17 labels of 192 bits: %d B" % (17 * 24))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
