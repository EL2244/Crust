#!/usr/bin/env python3
"""Three figures of proofs/glaze-joined.md and one of specs/glaze-joined.md that glaze_joined_rows.py does not print.
Run: python3 glaze_joined_constants.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes)

1. Reading the bound: the shortest proof of a block whose false proofs sum to a given level per hash call. The search keeps the 2^14
   leaves, the relation and the shape of the test of shortness, and runs over the rows of this test, the entries of a row, the layers,
   the positions, the degree tests, the combinations and the points. Each row of the test adds one entry, one sent value and 26 bits.
   Bytes are means, by argument() of _glaze_joined.py. The level of the lean statement is read from glaze_lean.out. Controls: at the level
   of Table 2 the search returns the layout of that table, and with 70 rows of the test no layout reaches the lean level.
2. Section 8: the price of the draws of the key (1.0, 0.663) at 7 of 10 in five rounds, which are the hidden piece and the 14 noises on
   it, by sampler() of glaze_key.py at the variances rounded to 2^-16. Control: the same sum at 17 of 25 is the figure of glaze_key.out.
3. Corollary A3: the count of Lemma F of proofs/glaze.md on the narrower key, from the two cases of glaze_layout.py. The mass is the
   bound at any centre for the variance 0.7^2, under that of Lemma K, times the factor 1 + 2^-60 of key generation. The step for
   programs is that of Lemma 11 at order 2^14. Controls: the count returns 890 and 968 of Glaze's keys, and a mass of 0.6 misses 511.
4. Section 3 of the specification: the chance that an honest rest at N = T, which is one piece of exact discrete Gaussians, is refused
   as too short. It is summed exactly, from the masses of the squared length under a tilt, and bounded by Chernoff's method.
   Control: a floor at 0.95 of the listed mean, in place of one half, is met often.
"""
from glaze_joined_rows import *

added = lambda xs: float(np.logaddexp2.reduce(np.minimum(xs, 0.0)))
SHORTNESS = {m: test(m, 32, 60, BIG, 6) for m in range(68, 77)}


def shortest(level, work, rows=SHORTNESS):
    """Bytes, rows of the test, (entries of a row, layers, positions, degree tests, combinations, points), the errors and their sum."""
    best = None
    for m, s, beta, q, rho, lp in ((m, s, beta, q, rho, lp) for m in rows if rows[m]["error"] < level for s in range(5, 41) for beta in range(1, 9)
                                   for q in range(14, 34) for rho in (5, 6) for lp in range(4, 8)):
        shape = lambda eta: argument(817 + m - M, 470 + m - M, 27 + m * 26 / 8 + 32, s, beta, q, eta, 14, work, rows[m]["error"], rho, lp)
        if added(shape(8)[1][1:]) <= level:
            size, errors, eta = next((*shape(e)[:2], e) for e in range(8, 99) if added(shape(e)[1]) <= level)
            best = min(best or (math.inf,), (size, m, (s, beta, q, eta, rho, lp), errors, added(errors)))
    return best


def show(x):
    return "%.0f B | %d | %d; %d; %d; %d; %d; %d | %s; %.2f" % (*x[:2], *x[2], " ".join("%.1f" % e for e in x[3]), x[4])


print("1. level; bits of work before points and positions | bytes | rows of the test | entries of a row; layers; positions; degree tests; combinations; points"
      " | log2 of the errors (degree test, combinations, points, positions, shortness); their sum")
lean = float(re.search(r"a block: 896 entries.*sum (-[\d.]+),", open(os.path.join(HERE, "glaze_lean.out")).read()).group(1))
now, printed = shortest(-192.6, (8, 14)), math.ceil(10 * lean) / 10
check(now[1:3] == (M, (17, 2, 21, 17, 5, 5)) and abs(now[0] - block()[0]) < 0.1, "control, -192.6; 8, 14 | " + show(now))
found = {(level, work): shortest(level, work) for level, work in ((printed, (8, 14)), (lean, (8, 14)), (printed, (10, 14)), (printed, (12, 14)), (printed, (8, 16)))}
for (level, work), x in found.items():
    check(x[4] <= level and x[0] > now[0], "%.2f; %d, %d | %s" % (level, *work, show(x)))
check(shortest(printed, (8, 14), {M: SHORTNESS[M]}) is None, "control, with %d rows the test alone errs at 2^%.1f, so no layout reaches %.1f" % (M, SHORTNESS[M]["error"], printed))
m = found[printed, (8, 14)][1]
big = next(x / 10 for x in range(65, 99) if test(m, 32, 60, x / 10, 6)["clip"] <= -85)
print("      with %d rows the clip is 2^%.1f at M = 6.5; M = %.1f brings it under 2^-85, at %.1f trials in place of %.1f and no byte"
      % (m, SHORTNESS[m]["clip"], big, big / SHORTNESS[m]["kept"], BIG / TEST["kept"]))

print("2. The draws of the key (1.0, 0.663) in five rounds: T of N | vectors | log2 of their price | with masks of 80 bits, as in eight steps")
key = centred.load("glaze_key.py")
for t, n in ((7, 10), (17, 25)):
    (alpha, noise), m, centre = keys.read(keys.ROWS[t, n]), n - t + 1, keys.recentred(t, n)
    vectors = [(alpha, 1)] + [(v, comb(m, g + 1)) for g, v in enumerate(noise)] + [(keys.ALPHA_0 / m, m)] * centre
    price = key["sampler"](vectors, "87 (1, 0.663)", True)[1]
    masks = np.logaddexp2(price, log2(comb(m, 2) * (2048 + 3840 * centre)) - 105.1)
    stored = re.search(r"87 \(1, 0.663\), 17 of 25 \| 9 .*520; (-[\d.]+)", open(os.path.join(HERE, "glaze_key.out")).read()).group(1)
    check(masks <= -73.9 and (t == 7 or "%.1f" % price == stored), "%s%d of %d | %d | %.2f | %.2f" % ("control, " * centre, t, n, sum(c for _, c in vectors), price, masks))

print("3. Lemma F: polynomials, rows | largest mass | log2 of the two cases | of the root of their sum | after the step for programs")
lay = centred.L


def guess(l, k, mass):
    cases = lay["two_cases"](l, k, mass)[:2]
    root = added(cases) / 2
    return *cases, root, root * (1 - 2.0 ** -14) + 2.0 ** -73.9 / LN2


mass = lay["largest_mass"](0.7 ** 2) * (1 + 2.0 ** -60)
for name, l, k, p, holds in (("", 7, 8, mass, lambda x: lay["seen_mass"](0.7 ** 2) <= mass <= 0.570 and x <= -511), ("", 7, 8, 0.570, lambda x: x <= -511),
                             ("control, ", 5, 6, 1 / 9, lambda x: -891 < x <= -890), ("control, ", 7, 8, 0.4, lambda x: -969 < x <= -968), ("control, ", 7, 8, 0.6, lambda x: x > -511)):
    x = guess(l, k, p)
    check(holds(x[3]), "%s%d, %d | %.5f | %.1f, %.1f | %.2f | %.2f" % (name, l, k, p, *x))
print("4. row, part | coefficients; deviation | least squared length | log2 of the chance to lie under it: exact; Chernoff | control, a floor at 0.95 of the mean")


def short(count, width, floor):
    """log2 of the chance that the squares of count draws sum to under floor: the sum over the tilted masses, and the bound with no sum."""
    x = np.arange(-40, 41)
    log_mgf = lambda lam: logsumexp(-x * x * (lam + 5e5 / width ** 2)) - logsumexp(-x * x * 5e5 / width ** 2)
    best = optimize.minimize_scalar(lambda lam: count * log_mgf(lam) + lam * (floor - 1), bounds=(0, 5), method="bounded")
    one = np.bincount(x * x, np.exp(-x * x * (best.x + 5e5 / width ** 2)), 2 ** 13)
    tilted = np.fft.irfft(np.fft.rfft(one / one.sum()) ** count)[:floor]
    return (best.fun + log(tilted @ np.exp(best.x * (np.arange(floor) - floor + 1)))) / LN2, best.fun / LN2


for r in [x for x in ROWS if x.n == x.t]:
    for part, (count, width) in enumerate(zip(r.sizes, r.widths), 1):
        mean = count * width ** 2 * 1000 // 10 ** 9
        x, control = short(count, width, mean // 2), short(count, width, mean * 95 // 100)
        check(x[0] <= x[1] < -170 and control[0] > -10, "%d, %d | %d; %.3f | %d | %.1f; %.1f | %.1f" % (r.no, part, count, width / 1000, mean // 2, *x, control[0]))
print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
