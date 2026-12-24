"""The variances of Glaze's key for the rows with N > T, the instance of grid MLWE that they give, and the terms that key
generation adds (proofs/glaze.md, Key, Table 3a and Corollary 2).

Run: python3 glaze_key.py   (under a minute)
The variances alpha and alpha_g are the optimum of group_terms.shares, raised by 0.05% and rounded to four digits. From T = 13
on the key is recentred: the public u_0 is the estimate of the empty group, with alpha_0 = 100, so the optimum is first divided
by 0.99. For each row the script prints the budget 1/alpha + 1/alpha_0 + sum C(m, g)/alpha_g in exact fractions, the deviation
of the sum of all pieces, the variance of a rest under least-squares weights, the deviations sigma_0 of the premise, and the
factor and the error of Lemma E2 of proofs/rime-variants.md when its map takes the whole gap sigma_*^2 - sigma_0^2, and the
divergence of order 2^14 of Rime's sampler, at its worst variance and summed over the hidden piece and the noises on it. Where
the factor lies under the floor of the arithmetic, the true log-ratio cannot be told from zero, and the floor is printed.
Controls: at 1/64 or 1/4096 of the gap the true log-ratio exceeds the factor; plain conditioning on the whole covariance matrix
of a small key returns one over the budget, and only with the term of u_0; variances rounded with no raise break the budget,
and variances fitted with no room for u_0 keep it without the term of u_0 and break it with the term.

Part 2 does the same for the keys in ML-DSA-87's format, and bounds the Renyi form of Lemma E2. Let X be the ratio of the true
mass of (s, estimates) to the map's, for one coefficient, and Psi(X) = X^a - 1 - a (X - 1), which is not negative. Under the
map X has mean 1, so the mean of X^a is 1 plus the true mean of Psi(X)/X. The ratio reads the estimates only through the
centre modulo 1, so that mean is at most its largest value given the centre, which is read on a grid with a margin from the
second differences. The mean over the centre, from the characters of its independent terms, is printed beside it. Checks: on
a row of Rime's suite 8 the mean is the exact value of grid_map.py, and at 1/64 of the gap the bound is void.

Part 3 prices key generation, where each party adds a noise of variance alpha_0 rho^2 / m to u_0: the sampler at these
variances, the masks, and the factor exp(Lambda_0) between the sum of m discrete Gaussians and one of the summed variance,
against the exact convolution. Controls: at the variance 0.3 the sum is seen to differ, and the formula fails with
vartheta(v) in place of vartheta(v / 2).

Part 4 serves Table 3e. At 5 of 7 the weights of the estimates are large, so the product in Lemma E2 asks for a wide gap, at which
the Renyi form is dear. The total weight Z of the map is a series in the characters of the centre, which gives its largest
value at any gap. Check: a direct sum over all noises and the piece returns Z.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, comb, exp, floor, log, log1p, log2, pi, sqrt

import numpy as np
from mpmath import mp, mpf

import _glaze_rows as gr
import group_terms as gt
from _glaze_key_rows import ALPHA_0, ROWS, budget, fit, read, recentred, rest

ORDER = 2 ** 14
KEYS = {"65": (gr.WIDE, (1280, 1536)), "87 (1, 0.663)": (gr.NARROW, (1792, 2048)), "87 (1, 1)": (gr.ONE, (1792, 2048))}


def conditioned(t, n, alpha, noise):
    """The variance of each piece given all other pieces, the estimates of all groups of 1 to m - 1 parties and u_0, from
    the covariance matrix of these values, with no use of the formula. Returns the least and the largest over the pieces."""
    sets = [set(u) for u in combinations(range(n), t - 1)]
    groups = [(set(), ALPHA_0)] + [(set(x), v) for g, v in enumerate(noise, start=1) for x in combinations(range(n), g)]
    holds = np.array([[0 if u & x else 1 for u in sets] for x, _ in groups], float)
    out = []
    for j in range(len(sets)):
        seen = np.vstack([np.delete(np.eye(len(sets)), j, axis=0), holds])
        cov = float(alpha) * seen @ seen.T + np.diag([0.0] * (len(sets) - 1) + [float(v) for _, v in groups])
        cross = float(alpha) * seen[:, j]
        out.append(float(alpha) - cross @ np.linalg.solve(cov, cross))
    return min(out), max(out)


@cache
def one(v, rounded):
    """log2 of the sampler's divergence at the variance v, and if asked at v rounded to 2^-16, as the crate deals it."""
    bits = gt.divergence((v.numerator, v.denominator, 0))[0]
    return max(bits, gt.divergence((round(v * 65536), 65536, 0))[0]) if rounded else bits


def sampler(vectors, key, rounded=False):
    """log2 of the largest divergence of one coefficient, and of the sum over all vectors, given as (variance, count)."""
    widths, (n1, n2) = KEYS[key]
    bits = [[one(v * Fraction(w, 1000) ** 2, rounded) for w in widths] for v, _ in vectors]
    total = sum(c * (n1 * 2.0 ** b[0] + n2 * 2.0 ** b[1] + 2.0 ** -118.1) for (_, c), b in zip(vectors, bits))
    return max(max(b) for b in bits), log2(total)


def grid_step(t, n, key):
    """The figures of Lemma E2 for a row and a key, and the map of each part as a function of the scale of the gap."""
    widths, sizes = KEYS[key]
    rho = [w / 1000 for w in widths]
    alpha, noise = read(ROWS[t, n])
    exact = budget(t, n, alpha, noise, recentred(t, n))
    b = float(exact)
    noises = [(v, comb(n - t + 1, g + 1)) for g, v in enumerate(noise)] + ([(ALPHA_0, 1)] if recentred(t, n) else [])
    classes = [(float(v), c) for v, c in noises]
    least = max((1 / (b * min(v for v, _ in classes))) ** 2, 2.0 ** -10)
    sigma0 = [floor(1e4 * sqrt(r * r - least)) / 1e4 for r in rho]
    build = lambda k: [gt.Map(float(alpha) * r * r, [(1, v * r * r, c) for v, c in classes], k * sqrt((r * r / b - s * s) / least))
                       for r, s in zip(rho, sigma0)]
    maps = build(1)
    assert all(abs(x.base - s * s) < 1e-9 for x, s in zip(maps, sigma0))
    both = lambda f, xs: sum(k * f(x) for k, x in zip(sizes, xs))
    grid, true = both(lambda x: x.printed, maps), both(lambda x: x.worst(), maps)
    control = max(both(lambda x: x.worst(), build(k)) for k in (1 / 8, 1 / 64))
    eps = 1e-11 + both(lambda x: 8 * float(np.finfo(np.longdouble).eps) * x.star / (2 * x.gap ** 2), maps)
    top = max(sqrt(2 * pi * x.gap) * (1 + gt.gm.vartheta(x.gap)) for x in maps)
    rate = min(sqrt(2 * pi * x.gap) * x.total.min() / max(1.3, top) for x in maps)
    err = sum(sizes) * (sum(c for _, c in classes) + 2) * gt.DRAW / rate + sum(sizes) * (1 - rate) ** 4096
    good = exact <= 1 and (true <= grid or true < eps) and control > max(grid, eps) and err <= 2.0 ** -307
    shown = "under the floor %.0e" % eps if grid < eps and true < eps else "under the factor" if true <= grid else "OVER"
    return dict(b=b, alpha=alpha, noise=noise, noises=noises, least=least, sigma0=sigma0, build=build, maps=maps, grid=grid,
                true=true, control=control, rate=rate, err=err, good=good, shown=shown)


def renyi(x, points=384):
    """For one coefficient: a bound on the divergence of order 2^14 of the true pair from the map's, and the same with the
    mean over the centre in place of the largest value."""
    s, values = gt.gm.span(x.star), []
    for j in range(points):
        true = gt.gm.normal(x.star, s - j / points)
        r = x.log_ratio(s, j / points)
        values.append(float((true / true.sum() * (np.expm1(np.minimum((ORDER - 1) * r, 700)) + (ORDER - 1) * np.expm1(-r))).sum()))
    values = np.array(values)
    margin = np.abs(np.roll(values, 1) - 2 * values + np.roll(values, -1)).max() / 4
    far = 4 * exp(-14 ** 2 / 2) * (exp(min(ORDER * x.printed, 700)) + 2 * ORDER / x.total.min())
    counts = getattr(x, "counts", [1] * len(x.terms))
    chars = [np.prod([gt.gm.character(v, 2 * pi * (k * w % 1)) ** c for (w, v), c in zip(x.terms, counts)]) for k in range(1, 40)]
    series = np.fft.rfft(values).real / points
    return log1p(values.max() + margin + far) / (ORDER - 1), log1p(series[0] + 2 * series[1:40] @ chars) / (ORDER - 1)


def log2_vartheta(w):
    """log2 of vartheta(w), also where a float cannot hold it."""
    return 1 - 2 * pi * pi * w / log(2) + log2(sum(exp(-2 * pi * pi * w * (x * x - 1)) for x in range(1, 40)))


def summed(v, m, reach=8):
    """The largest |log-ratio| between the sum of m discrete Gaussians of variance v and one of variance m v, over the
    values within reach deviations of zero, from an exact convolution in integers of 512 bits after the point."""
    mp.prec = 700
    v = mpf(v.numerator) / v.denominator
    half = ceil((30 + reach) * mp.sqrt(v))
    single = np.array([int(mp.exp(-mpf(x * x) / (2 * v)) * 2 ** 512) for x in range(-half, half + 1)], dtype=object)
    total = single
    for _ in range(m - 1):
        total = np.convolve(total, single) >> 512
    wide = [mp.exp(-mpf(x * x) / (2 * m * v)) for x in range(-m * half, m * half + 1)]
    a, b, near = mpf(int(total.sum())), mp.fsum(wide), int(reach * mp.sqrt(m * v))
    return float(max(abs(mp.log(int(total[m * half + x]) / a * b / wide[m * half + x])) for x in range(near + 1)))


print("T of N | alpha; alpha_1, ... | alpha_0 | budget | sum of pieces over rho | rest | least gap | sigma_0 | log2 Lambda_grid"
      " | true log-ratio | control at a smaller gap | log2 error of the map | log2 of the sampler's divergence: worst, all vectors")
ok = True
for (t, n), text in ROWS.items():
    x = grid_step(t, n, "65")
    worst, vectors = sampler([(x["alpha"], 1)] + x["noises"], "65")
    ok = ok and x["good"] and vectors <= -73.9
    print("%d of %d | %s | %s | %.5f | %.0f | %.2f | %.3f | %.4f, %.4f | %.2f | %s | %.0e | %.0f | %.1f, %.1f" %
          (t, n, text, "100" if recentred(t, n) else "none", x["b"], sqrt(x["alpha"] * comb(n, t - 1)),
           rest(t, n, x["alpha"], x["noise"]), sqrt(x["least"]), *x["sigma0"], log2(x["grid"]), x["shown"], x["control"],
           log2(x["err"]), worst, vectors))

gain = max(rest(r.t, r.n, *read(ROWS[r.t, r.n]), False, r.signers) - rest(r.t, r.n, *read(ROWS[r.t, r.n]), True, r.signers)
           for r in gr.table_3() + gr.TABLE_3B if recentred(r.t, r.n))
weights = [fit(r.t, r.n, *read(ROWS[r.t, r.n]), True, r.signers)[2][-1] for r in gr.table_3() + gr.TABLE_3B if recentred(r.t, r.n)]
print("a rest that also reads u_0 is shorter in variance by at most %.0e; it gives u_0 a weight of %.0e to %.0e" % (gain, min(weights), max(weights)))

alpha, noise = read(ROWS[5, 7])
low, high = conditioned(5, 7, alpha, noise)
counted, left_out = (1 / float(budget(5, 7, alpha, noise, x)) for x in (True, False))
ok = ok and high - low < 1e-9 and abs(low - counted) < 1e-9 and abs(low - left_out) > 1e-3
print("control, 5 of 7 with u_0 published: variance by conditioning %.6f; one over the budget %.6f, and %.6f without the term of u_0"
      % (low, counted, left_out))
b = budget(7, 10, *read("5.023; 20.08, 15.12, 19.51"), False)
ok = ok and b > 1
print("control, 7 of 10 rounded with no raise (5.023; 20.08, 15.12, 19.51): budget %.5f" % b)
for t, n in ((13, 19), (14, 20), (17, 25)):
    alpha, noise = read(ROWS[t, n])
    narrow = alpha * Fraction(99, 100), [v * Fraction(99, 100) for v in noise]
    without, counted = budget(t, n, *narrow, False), budget(t, n, *narrow, True)
    ok = ok and without <= 1 < counted
    print("control, %d of %d at 0.99 of its variances: budget %.5f without the term of u_0, %.5f with it" % (t, n, without, counted))

print("\n2. Keys in ML-DSA-87's format: key, T of N | budget | estimates | sigma_0 | gap^2 | Lambda_grid (log2) | true log-ratio"
      " | control at a smaller gap | rate; log2 error of the map | log2 of the sampler's divergence: worst, all vectors"
      " | log2 of the Renyi form: bound, mean | bits at 2^-192: factor, Renyi form")
for key in list(KEYS)[1:]:
    for t, n in ((13, 19), (17, 25)):
        x, sizes = grid_step(t, n, key), KEYS[key][1]
        worst, vectors = sampler([(x["alpha"], 1)] + x["noises"], key, True)
        bound, mean = (sum(k * r for k, r in zip(sizes, col)) for col in zip(*map(renyi, x["maps"])))
        ok = ok and x["good"] and vectors <= -80 and mean <= bound <= 2 ** -7.5 and x["grid"] <= (1.38 if "663" in key else 2 ** -14.6)
        print("%s, %d of %d | %.5f | %d | %.4f, %.4f | %.5f, %.5f | %.4g (%.2f) | %.4g | %.0e | %.3f; %.0f | %.1f, %.1f | %.2f, %.2f | %.4f, %.4f" %
              (key, t, n, x["b"], sum(c for _, c in x["noises"]), *x["sigma0"], *(y.gap for y in x["maps"]), x["grid"], log2(x["grid"]),
               x["true"], x["control"], x["rate"], log2(x["err"]), worst, vectors, log2(bound), log2(mean), x["grid"] / log(2),
               bound / log(2) + 192 / ORDER))
step = max(Fraction(1, 2 ** 17) / (v * Fraction(w, 1000) ** 2) for x in ROWS.values() for v in [read(x)[0]] + read(x)[1] for w in gr.NARROW)
ok = ok and all(budget(t, n, *read(x), recentred(t, n)) / (1 - step) <= 1 for (t, n), x in ROWS.items())
print("variances rounded to 2^-16 move by a share of %.1e at most, inside the room of every budget" % step)
row = next(r for r in gt.rows(8) if (r["T"], r["N"]) == (4, 7))
x = gt.gm.Map(row["vp2"] / 256, gt.bare(row, 1))
(bound, mean), exact = renyi(x), x.renyi()
ok = ok and abs(mean / exact - 1) < 1e-3 and exact <= bound
print("check, second part of Rime's suite 8 at 4 of 7: bound %.4e, mean %.4e, exact value of grid_map.py %.4e" % (bound, mean, exact))
void = 2048 * renyi(grid_step(17, 25, "87 (1, 0.663)")["build"](1 / 8)[1])[0]
ok = ok and void > 1
print("control, the narrower key at 17 of 25 with 1/64 of the gap: the bound is %s 1" % ("over" if void > 1 else "under"))

print("\n3. Key generation: key, T of N | m | variances of a party's noise | log2 of the sampler's divergence there | vectors made exact;"
      " log2 of their sum | log2 of the masks' term | log2 of both | log2 Lambda_0 | hidden values; log2")
for key, cells in (("65", list(ROWS)), ("87 (1, 0.663)", [(13, 19), (17, 25)]), ("87 (1, 1)", [(13, 19), (17, 25)])):
    widths, sizes = KEYS[key]
    for t, n in cells:
        (alpha, noise), m, centred = read(ROWS[t, n]), n - t + 1, recentred(t, n)
        own = [(ALPHA_0 / m, m)] if centred else []
        vectors = [(alpha, 1)] + [(v, comb(m, g + 1)) for g, v in enumerate(noise)] + own
        total = sampler(vectors, key, True)[1]
        masks = log2(comb(m, 2) * (sizes[1] + centred * sum(sizes))) - 105.1
        each = [ALPHA_0 / m * Fraction(w, 1000) ** 2 for w in widths]
        # ln((1 + th)/(1 - th)) is at most 2 th / (1 - th^2), and th < 2^-60 here.
        parts = [log2(2 * (m - 1) * k) + log2_vartheta(float(v) / 2) for k, v in zip(sizes, each)]
        lam = max(parts) + log2(sum(2.0 ** (p - max(parts)) for p in parts) * (1 + 2.0 ** -50))
        pairs, groups = list(combinations(range(m), 2)), [g for k in range(1, m) for g in combinations(range(m), k)]
        hidden = 3 * m + 4 * len(pairs) + 1 + len(groups)  # a secret, a coin and a string each; four keys a pair; a seed; noise keys
        both = log2(2.0 ** total + 2.0 ** masks)
        ok = ok and both <= -78 and (lam < -53 or not centred) and hidden < 2 ** m + 2 * m * m + m
        print("%s, %d of %d | %d | %s | %s | %d; %.1f | %.1f | %.1f | %s | %d; %.2f" %
              (key, t, n, m, "%.2f, %.2f" % tuple(each) if centred else "none", "%.1f" % sampler(own, key, True)[0] if centred else "none",
               sum(c for _, c in vectors), total, masks, both, "%.1f" % lam if centred else "none", hidden, log2(hidden)))
print("one coefficient, sum of m draws of variance v against one draw: v, m | log2 of the true log-ratio | of the formula | of the formula at vartheta(v)")
for v, m in [(ALPHA_0 / m * Fraction(w, 1000) ** 2, m) for w in (663, 1000) for m in (7, 9)] + [(Fraction(3, 10), 9)]:
    th = lambda w: (m - 1) * log((1 + gt.gm.vartheta(w)) / (1 - gt.gm.vartheta(w))) if w < 1 else 2 * (m - 1) * gt.gm.vartheta(w)
    true, formula, wrong = summed(v, m), th(float(v) / 2), th(float(v))
    ok = ok and wrong < true <= formula and (v > 1 or true > 2.0 ** -10)
    print("%.3f, %d | %.1f | %.1f | %.1f" % (v, m, log2(true), log2(formula), log2(wrong)))


def summed_map(r, sigma0, alpha, classes, unit=2.0 ** -60):
    """The map of Lemma E2 at the deviation sigma0, whose factor takes the largest total weight Z from its series. All
    variances are rounded to the unit."""
    cut = lambda v: round(v * r * r / unit) * unit
    given = [(1, cut(v), c) for v, c in classes]
    plain = gt.Map(cut(alpha), given)
    x = gt.Map(cut(alpha), given, sqrt((plain.star - sigma0 ** 2) / plain.gap))
    x.product, th = x.printed, gt.gm.vartheta
    x.printed = log(x.total.max() + 1e-12) + log1p(th(4096 * x.base)) - log1p(-th(x.star)) - log1p(-th(4096 * x.base * x.gap / x.star))
    return x


def direct(x):
    """Z at each fraction, summed over all values of the noises of each class and of the piece, with no series."""
    centre, mass = np.zeros(1), np.ones(1)
    for (w, v), c in zip(x.terms, x.counts):
        one, total = gt.gm.normal(v, gt.gm.span(v, 12)[:-1]).astype(float), np.ones(1)
        for _ in range(c):
            total = np.convolve(total, one / one.sum())
        keep = total > 1e-22
        values = (np.arange(len(total)) - len(total) // 2)[keep]
        centre, mass = np.add.outer(centre, w * values).ravel(), np.outer(mass, total[keep]).ravel()
    near = [(f / 64 + centre + 0.5) % 1 - 0.5 for f in range(64)]
    return np.array([sum(np.exp(-(z + y) ** 2 / (2 * x.gap)) for y in (-1, 0, 1)) @ mass for z in near]) / sqrt(2 * pi * x.gap)


print("\n4. Table 3e: the narrower key in ML-DSA-87's format at 5 of 7, at the deviations of part 2, with Z from its series")
key, (alpha, noise) = "87 (1, 0.663)", read(ROWS[5, 7])
sizes, classes = KEYS[key][1], [(float(v), comb(3, g + 1)) for g, v in enumerate(noise)]
build = lambda sigma0: [summed_map(w / 1000, s, float(alpha), classes) for w, s in zip(gr.NARROW, sigma0)]
both = lambda f, xs: sum(k * f(x) for k, x in zip(sizes, xs))
maps = build((0.9995, 0.6622))
grid, true, apart = both(lambda x: x.printed, maps), both(lambda x: x.worst(), maps), max(np.abs(direct(x) - x.total).max() for x in maps)
bound, mean = (sum(k * r for k, r in zip(sizes, col)) for col in zip(*map(renyi, maps)))
rate = min(sqrt(2 * pi * x.gap) * x.total.min() / 1.3 for x in maps)
err = sum(sizes) * (6 + 2) * gt.DRAW / rate + sum(sizes) * (1 - rate) ** 4096
worst, vectors = sampler([(alpha, 1)] + [(v, comb(3, g + 1)) for g, v in enumerate(noise)], key, True)
finer = both(lambda x: renyi(x, 1536)[0], maps)
ok = ok and true <= grid <= 2.21 and apart < 1e-12 and mean <= finer <= bound <= 2 ** -6.1 and err <= 2.0 ** -307 and vectors <= -80
print("gap^2 %.5f, %.5f | Z from %.5f to %.5f, and %.5f to %.5f; the direct sum agrees within 1e-12: %s | Lambda_grid %.4g, true log-ratio %.4g;"
      " by the product of Lemma E2 %.0f | rate %.3f; log2 error of the map %.0f | sampler %.1f, %.1f | log2 of the Renyi form: bound %.2f, on a finer grid %.2f, mean %.2f"
      " | bits at 2^-192: factor %.4f, Renyi form %.4f"
      % (*(x.gap for x in maps), *(f(x.total) for x in maps for f in (np.min, np.max)), apart < 1e-12, grid, true, both(lambda x: x.product, maps),
         rate, log2(err), worst, vectors, log2(bound), log2(finer), log2(mean), grid / log(2), bound / log(2) + 192 / ORDER))
dealt = [summed_map(w / 1000, s, float(alpha), classes, 2.0 ** -16) for w, s in zip(gr.NARROW, (0.9995, 0.6622))]
again = both(lambda x: x.printed, dealt), both(lambda x: renyi(x)[0], dealt)
ok = ok and again[0] <= 2.21 and again[1] <= 2 ** -6.1
print("at variances rounded to 2^-16, as the crate deals them: Lambda_grid %.4g, log2 of the Renyi form %.2f" % (again[0], log2(again[1])))
wide = grid_step(5, 7, key)
loose = sum(k * renyi(x)[0] for k, x in zip(sizes, wide["maps"]))
void = 2048 * renyi(summed_map(0.663, sqrt(maps[1].star - maps[1].gap / 64), float(alpha), classes))[0]
ok = ok and loose > 2 ** -6.1 and void > 1
print("controls: at the gap of Lemma E2 (deviations %.4f, %.4f) Lambda_grid is %.3f and the Renyi form costs %.2f bit; at 1/64 of the gap the bound is %s 1"
      % (*wide["sigma0"], wide["grid"], loose / log(2) + 192 / ORDER, "over" if void > 1 else "under"))
masks = log2(comb(3, 2) * sizes[1]) - 105.1
worst, piece = sampler([(Fraction(1), 1)], key)
ok = ok and log2(2.0 ** vectors + 2.0 ** masks) <= -80 and piece <= -80
print("key generation at 5 of 7: masks 2^%.1f, with the vectors 2^%.1f; one piece at N = T: a coefficient 2^%.1f, the vector 2^%.1f"
      % (masks, log2(2.0 ** vectors + 2.0 ** masks), worst, piece))
print("all bounds and controls hold" if ok else "FAILED")
