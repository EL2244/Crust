"""What key generation in five rounds reads of the nine classes of the joined form (proofs/glaze-keygen.md, version 2).

Run: python3 glaze_keygen_joined.py   (about a minute)
Part 1 takes the budget at the integer variances, the sizes of Lemma D (b) and the chance that an honest u_0 passes 2^18.
Part 2 gives Lambda_0 of Lemma G' (f), and the factor on one coefficient of the first part, which Lemma F reads.
Part 3 bounds the chance that an honest rest is too short, on exact discrete Gaussians: a Chernoff bound on the squared
length, from the characteristic function of a coefficient, with the rounding to 1/D at its worst.
Part 4 takes both forms of the grid step on the narrower key at the integer variances, with m noises of a party for the
one of u_0, and prices the draws and masks of a run.
Controls: variances at 0.999 break each budget, a first width of 0.6 breaks the factor, and a floor at 0.9 of the mean
in place of one half is met often. With one noise of the m left out, the grid step is void or dear.
"""
from fractions import Fraction
from math import comb, exp, lcm, log, log2, pi, sqrt
from pathlib import Path

import numpy as np

from _glaze_narrower import SIGMA0, Levelled, plain_map

base = {"__file__": __file__}
exec(Path(__file__).with_name("glaze_keygen.py").read_text().split("\nif sys.argv")[0].split("\nok = True")[0], base)
variances, budget, most, weights, table, spread, recentred, BITS = (
    base[x] for x in ("variances", "budget", "most", "weights", "table", "spread", "recentred", "BITS"))
KEYS = [("65 (7.2, 1.475)", (7200, 1475), (5, 6)), ("87 (1.0, 0.663)", (1000, 663), (7, 8)), ("87 (0.7, 0.45)", (700, 450), (7, 8))]
FLOORS = {(7, 10): {7: 1856}, (13, 19): {13: 2246, 19: 389}, (17, 25): {17: 2402, 25: 353}}
ok = True


def line(good, text):
    global ok
    ok = ok and good
    print(("ok    " if good else "FAILS ") + text)


def step(w, m):
    """ln of the factor on one coefficient, for m draws of variance w."""
    theta = 2 * sum(exp(-pi * pi * w * x * x) for x in range(1, 9))
    return (m - 1) * 2 * theta / (1 - theta * theta)


def short(t, n, size, widths, part, count, share):
    """log2 of a bound on the chance that the squared length of this part is under the share of its listed mean."""
    m, beta = n - t + 1, weights(t, n, size)
    d, v = lcm(*range(1, m + 1)), [x[part] / 2 ** 16 for x in variances(t, n, widths)]
    terms = [(v[a], x / (d << BITS), comb(n - size, j) * comb(size - 1, a - j))
             for a, row in enumerate(table(t, n, size, beta)) for j, x in enumerate(row)]
    mean = FLOORS[t, n][size] / 1000 * (widths[part] / 1000) ** 2
    reach = (sqrt(share * mean) + 1 / (2 * d)) ** 2
    g, k = np.linspace(-12, 12, 4801), np.arange(-6, 7)[:, None]
    best = 0.0
    for lam in np.linspace(0.02, 1.2, 60) / mean:
        # E exp(-lam X^2) is the mean over a normal g of the characteristic function of X at sqrt(2 lam) g.
        logs = np.zeros_like(g)
        for var, w, c in terms:
            at = w * sqrt(2 * lam) * g
            logs += c * np.log(np.exp(-var * (at + 2 * pi * k) ** 2 / 2).sum(0) / np.exp(-var * (2 * pi * k) ** 2 / 2).sum())
        moment = float((np.exp(logs - g * g / 2)).sum() * (g[1] - g[0]) / sqrt(2 * pi)) + 2.0 ** -100
        best = min(best, count * (log(moment) + lam * reach) / log(2))
    return best


print("1. key, T of N | budget at the integers; at 0.999 | log2 of the largest value, sum of a level, Y and scaled share | log2 of the chance that u_0 passes 2^18")
for name, widths, (l, k) in KEYS:
    for t, n in FLOORS:
        m, v = n - t + 1, variances(t, n, widths)
        top = [most(max(x)) for x in v[:m]]
        level = max(top[a] * comb(n - 1, a) for a in range(m))
        y = max(spread(t, n, s, weights(t, n, s), lambda a, x: abs(x) * top[a]) for s in FLOORS[t, n])
        share = top[m - 1] * comb(n - 1, m - 1) * lcm(*range(1, m + 1))
        tail = None
        if recentred(t, n):
            dev = [sqrt((comb(n, m) * v[m - 1][p] + n * v[m][p]) / 2 ** 16) for p in (0, 1)]
            tail = max(log2(512 * c) - (2 ** 18 / s) ** 2 / 2 / log(2) for c, s in zip((l, k), dev)) + 1
        b, c = budget(t, n, widths), budget(t, n, widths, Fraction(999, 1000))
        line(b < Fraction(9996, 10000) and c > 1 and max(top) < 2 ** 13 and level < 2 ** 29 and y < 2 ** 54 and share < 2 ** 41 and (tail or -99) < -22,
             "%s, %d of %d | %.5f; %.5f | %.1f, %.1f, %.1f, %.1f | %s" % (
                 name, t, n, b, c, log2(max(top)), log2(level), log2(y), log2(share), "none" if tail is None else "%.0f" % max(tail, -999)))

print("2. key, T of N | log2 Lambda_0 | log2 of the factor less one on a coefficient of the first part")
for name, widths, (l, k) in KEYS:
    for t, n in [x for x in FLOORS if recentred(*x)]:
        m = n - t + 1
        w = [x / 2 ** 16 for x in variances(t, n, widths)[m]]
        total, first = 256 * (l * step(w[0], m) + k * step(w[1], m)), step(w[0], m)
        line(total < 2.0 ** (-53 if widths[1] > 450 else -16 if t == 17 else -25) and first < 2.0 ** -72, "%s, %d of %d | %.2f | %.1f" % (name, t, n, log2(total), log2(max(first, 2.0 ** -999))))
line(step(100 / 9 * 0.36, 9) > 2.0 ** -60, "control: at a first width of 0.6 the factor less one is 2^%.1f at 17 of 25" % log2(step(100 / 9 * 0.36, 9)))

print("3. key, T of N, signers | log2 of the chance that a rest is too short: first part, second part | control, a floor at 0.9 of the mean")
for name, widths, (l, k) in KEYS:
    for (t, n), sizes in FLOORS.items():
        for size in sizes:
            x = [short(t, n, size, widths, p, 256 * c, 0.5) for p, c in enumerate((l, k))]
            control = short(t, n, size, widths, 0, 256 * l, 0.9)
            line(max(x) < (-162 if (widths[1], t) == (450, 7) else -170) and control > -20, "%s, %d of %d, %d | %.1f, %.1f | %.1f" % (name, t, n, size, *x, control))
print("4. T of N on (0.7, 0.45) | log2 Lambda_grid of Lemma D1; least gap^2, least rate | d at order 1,024 | log2 of the price of draws and masks | d with one noise left out")
key = {}
exec(Path(__file__).with_name("glaze_key.py").read_text().split('\nprint("T of N')[0], key)
exec("def summed_map" + Path(__file__).with_name("glaze_key.py").read_text().split("\ndef summed_map")[1].split("\n\n\n")[0], key)
key["ORDER"], key["KEYS"]["here"] = 1024, ((700, 450), (1792, 2048))
for (t, n), printed in zip(FLOORS, (-11.2, -40.9, -60.8)):
    m, v = n - t + 1, variances(t, n, (700, 450))

    def parts(noises):
        """For each part the width, the variance of the piece and the classes of estimates, over the squared width."""
        for p, w in enumerate((0.7, 0.45)):
            x = [y[p] / 2 ** 16 / (w * w) for y in v]
            yield w, x[m - 1], [(x[g - 1], comb(m, g)) for g in range(1, m)] + [(noises * y, 1) for y in x[m:]]

    def order(noises):
        if any(1 / (1 / a + sum(c / y for y, c in given)) * w * w <= s * s for (w, a, given), s in zip(parts(noises), (0.6995, 0.4498))):
            return float("inf")
        return sum(c * key["renyi"](key["summed_map"](w, s, a, given, 2.0 ** -16))[0] for c, (w, a, given), s in zip((1792, 2048), parts(noises), (0.6995, 0.4498)))

    new = [Levelled(plain_map(w, s, a, given)) for (w, a, given), s in zip(parts(m), SIGMA0)]
    both = lambda f: 1792 * f(new[0]) + 2048 * f(new[1])
    grid = log2(min(both(lambda x: x.product), max(both(lambda x: x.series), 1e-12)))
    alpha, noise = base["read"](base["ROWS"][t, n])
    own = [(base["ALPHA_0"] / m, m)] if recentred(t, n) else []
    draws = key["sampler"]([(alpha, 1)] + [(y, comb(m, g + 1)) for g, y in enumerate(noise)] + own, "here", True)[1]
    price = log2(2.0 ** draws + comb(m, 2) * (2048 + bool(own) * 3840) * 2.0 ** -105.1)
    gap, rate, d, less = min(x.x.gap for x in new), min(x.rate for x in new), order(m), order(m - 1) if own else None
    line(grid <= printed and gap > 2.0 ** -10 and rate > 0.06 and d <= 0.213 and price <= -80.1 and (less is None or less > 1),
         "%d of %d | %.2f; %.5f, %.3f | %.4f | %.3f | %s" % (t, n, grid, gap, rate, d, price, "none" if less is None else "void" if less > 1e9 else "%.0f" % less))
print("all bounds and controls hold" if ok else "A BOUND OR A CONTROL FAILS")
