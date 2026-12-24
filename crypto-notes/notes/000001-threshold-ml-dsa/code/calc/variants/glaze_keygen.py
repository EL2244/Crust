"""The constants and counts of Glaze's key generation in five rounds (specs/glaze-keygen.md, proofs/glaze-keygen.md).

Run: python3 glaze_keygen.py   (seconds; with the argument rust it prints the table of weights of the crate alone)
Part 1 rounds each variance to 2^-16, as the samplers read it, and takes the budget at these integers in exact fractions.
Part 2 solves the normal equations of a share on a party's own estimates in exact fractions, with no weight on u_0, rounds the
weights to 2^-30, and gives the variance of a rest at these integers. It bounds the sums that the programs form, for all
values that the sampler can return. Part 3 counts bytes and work, and part 4 the small terms of the bound.
Part 5 takes the grid step of glaze_key.py again at the integer variances, with m noises of a party for the one of u_0.
Controls: variances at 0.999 of the table break a budget, the weights of another size leave a longer rest, the expansion in
finite differences fails with its last term dropped, and weights in units of 2^-40 break the bound on a word.
"""
import hashlib
import sys
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, exp, lcm, log2, sqrt
from pathlib import Path

from _glaze_key_rows import ALPHA_0, ROWS, fit, read, recentred

BITS = 30
SIZES = {(5, 7): [5], (6, 9): [6], (7, 10): [7], (8, 12): [8], (9, 13): [9], (11, 15): [11], (13, 19): [13, 14, 16, 19],
         (14, 20): [14], (17, 25): [17, 18, 19, 21, 25]}
FORMATS = [("65", (7200, 1475), (5, 6), list(ROWS)), ("87 (1, 1)", (1000, 1000), (7, 8), [(13, 19), (17, 25)]),
           ("87 (1, 0.663)", (1000, 663), (7, 8), [(13, 19), (17, 25)])]
KEM, IDENTITY, SIGNATURE = 1568, 2592, 4627


def nearest(x):
    return (2 * x.numerator + x.denominator) // (2 * x.denominator)


def variances(t, n, widths, factor=1):
    """Numerators over 2^16, in both parts: the noises of groups of 1 to m - 1, the piece, and a party's own noise."""
    alpha, noise = read(ROWS[t, n])
    own = [ALPHA_0 / (n - t + 1)] if recentred(t, n) else []
    return [[nearest(factor * v * Fraction(w, 1000) ** 2 * 2 ** 16) for w in widths] for v in noise + [alpha] + own]


def budget(t, n, widths, factor=1):
    m, v = n - t + 1, variances(t, n, widths, factor)
    count = [comb(m, g) for g in range(1, m)] + [1] + [Fraction(1, m)] * (len(v) - m)
    return max(sum(c * Fraction(w, 1000) ** 2 * 2 ** 16 / x[p] for c, x in zip(count, v)) for p, w in enumerate(widths))


def most(v):
    """A bound on the size of a value of the sampler at the variance v / 2^16: 255 2^J from the table, and half the sum of at
    most 14 fair bits on each of the J lower levels."""
    j = 0
    while v > 496 * 4 ** j * 2 ** 16:
        j += 1
    return 262 * 2 ** j


def kinds(t, n, size):
    return [(s, a) for s in range(1, n - t + 1) for a in range(s) if a < size and s - 1 - a <= n - size]


def solve(rows):
    d = len(rows)
    for j in range(d):
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(d):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [r[d] for r in rows]


def model(t, n, size):
    """For each count k of a piece's holders in the set: the number of such pieces, and how often each kind holds one."""
    m, ks = n - t + 1, kinds(t, n, size)
    counts = [k for k in range(1, m + 1) if m - k <= n - size]
    pieces = {k: comb(size - 1, k - 1) * comb(n - size, m - k) for k in counts}
    holds = {k: [comb(k - 1, a) * comb(m - k, s - 1 - a) for s, a in ks] for k in counts}
    groups = [comb(size - 1, a) * comb(n - size, s - 1 - a) for s, a in ks]
    return ks, pieces, holds, groups


def weights(t, n, size, bits=BITS):
    (alpha, noise), (ks, pieces, holds, groups) = read(ROWS[t, n]), model(t, n, size)
    rows = [[alpha * sum(pieces[k] * holds[k][x] * holds[k][y] for k in pieces) + (x == y) * groups[x] * noise[ks[x][0] - 1]
             for y in range(len(ks))] + [alpha * sum(Fraction(pieces[k] * holds[k][x], k) for k in pieces)] for x in range(len(ks))]
    return [nearest(b * 2 ** bits) for b in solve(rows)]


def table(t, n, size, beta, bits=BITS):
    """W[a][j], the weight in Y of the input of a set of a other parties, of which j are idle."""
    m, ks = n - t + 1, kinds(t, n, size)
    d, b = lcm(*range(1, m + 1)), dict(zip(ks, beta))
    out = [[-d * b.get((a + 1, a - j), 0) for j in range(min(a, n - size) + 1)] for a in range(m - 1)]
    omega = lambda k: sum(w * comb(k - 1, a) * comb(m - k, s - 1 - a) for (s, a), w in b.items())
    return out + [[(d // (m - j) << bits) - d * omega(m - j) for j in range(min(m - 1, n - size) + 1)]]


def spread(t, n, size, beta, f, bits=BITS):
    """The sum of f(level, weight) over all inputs of a rest."""
    w = table(t, n, size, beta, bits)
    return sum(comb(n - size, j) * comb(size - 1, a - j) * f(a, x) for a, row in enumerate(w) for j, x in enumerate(row))


def variance(t, n, size, beta):
    (alpha, noise), d = read(ROWS[t, n]), lcm(*range(1, n - t + 2))
    return spread(t, n, size, beta, lambda a, x: (noise + [alpha])[a] * Fraction(x, d << BITS) ** 2)


def differences(row):
    row = list(row)
    for a in range(1, len(row)):
        for j in range(len(row) - 1, a - 1, -1):
            row[j] -= row[j - 1]
    return row


def dealt(n, m):
    """For each party, the seeds that it deals: the member of rank x mod m deals the set at place x."""
    out = [0] * n
    for x, h in enumerate(combinations(range(n), m)):
        out[h[x % m]] += 1
    return out


def lines(r, m):
    return sum(comb(r, a) for a in range(m + 1))


def additions(r, m, memo={}):
    """Additions of lines in one transform of a table of the sets of at most m among r parties."""
    if r == 0 or m == 0:
        return 0
    if (r, m) not in memo:
        memo[r, m] = lines(r - 1, m - 1) + additions(r - 1, m) + additions(r - 1, m - 1)
    return memo[r, m]


ALL = {(t, n, s): weights(t, n, s) for (t, n), sizes in SIZES.items() for s in sizes}
if sys.argv[1:] == ["rust"]:
    for (t, n, s), beta in ALL.items():
        print("    (%d, %d, %d, &[%s])," % (t, n, s, ", ".join(str(b) for b in beta)))
    sys.exit()

ok = True
print("1. format, T of N | numerators over 2^16 of the piece; of a party's noise | budget at the integers | largest value | log2 of the largest sum of a level, and of a scaled share")
for name, widths, _, cells in FORMATS:
    for t, n in cells:
        m, v = n - t + 1, variances(t, n, widths)
        top = max(most(max(x)) * comb(n - 1, a) for a, x in enumerate(v[:m]))
        share = lcm(*range(1, m + 1)) * most(max(v[m - 1])) * comb(n - 1, m - 1)
        ok = ok and budget(t, n, widths) <= 1 and top < 2 ** 29 and share < 2 ** 41 and most(max(map(max, v))) < 2 ** 13
        print("%s, %d of %d | %d, %d; %s | %.6f | %d | %.1f, %.1f" % (name, t, n, *v[m - 1], "%d, %d" % tuple(v[m]) if v[m:] else "none",
                                                              budget(t, n, widths), most(max(map(max, v))), log2(top), log2(share)))
over = [budget(t, n, widths, Fraction(999, 1000)) > 1 for _, widths, _, cells in FORMATS for t, n in cells]
ok = ok and all(over)
print("control, all variances times 0.999: %d budgets of %d pass 1" % (sum(over), len(over)))
alone = [budget(t, n, (1000, 663)) + (n - t) / ALPHA_0 for t, n in ((13, 19), (17, 25))]
print("with the hidden piece shown under one noise of the m, the budget is %.2f at 13 of 19 and %.2f at 17 of 25" % tuple(alone))
for name, widths, (l, k), cells in FORMATS:
    for t, n in cells:
        if recentred(t, n):
            v, m = variances(t, n, widths), n - t + 1
            dev = [sqrt((comb(n, m) * v[m - 1][p] + n * v[m][p]) / 2 ** 16) for p in range(2)]
            tail = sum(256 * c * 2 * exp(-(2 ** 18 / d) ** 2 / 2) for c, d in zip((l, k), dev))
            ok = ok and tail < 2 ** -22
            print("%s, %d of %d: u_0 has deviations %.0f and %.0f, and passes 2^18 with chance under 2^%.0f" % (name, t, n, *dev, max(ceil(log2(tail)) if tail else -999, -999)))

print("\n2. T of N, size | weights | largest over 2^30 | variance of a rest; by least squares in floating point; with a weight on u_0 | log2 of the bound on |Y|")
for (t, n, s), beta in ALL.items():
    alpha, noise = read(ROWS[t, n])
    left, order, w = fit(t, n, alpha, noise, False, s)
    bound = max(spread(t, n, s, beta, lambda a, x: abs(x) * most(max(variances(t, n, widths)[a])))
                for _, widths, _, cells in FORMATS if (t, n) in cells)
    exact = all(sum(c * comb(j, x) for x, c in enumerate(differences(row))) == row[j] for row in table(t, n, s, beta) for j in range(len(row)))
    here = variance(t, n, s, beta)
    ok = ok and order == kinds(t, n, s) and abs(here - left) < 1e-6 and bound < 2 ** 54 and exact and max(map(abs, beta)) < 2 ** 30
    print("%d of %d, %d | %d | %.4f | %.5f; %.5f; %s | %.1f" % (t, n, s, len(beta), max(map(abs, beta)) / 2 ** BITS, here, left,
          "%.5f" % fit(t, n, alpha, noise, True, s)[0] if recentred(t, n) else "none", log2(bound)))
text = "".join("%d %d %d %s\n" % (*key, " ".join(map(str, beta))) for key, beta in ALL.items())
print("%d weights; SHA3-256 of the lines 'T N size weights': %s" % (sum(map(len, ALL.values())), hashlib.sha3_256(text.encode()).hexdigest()))
other = dict(zip(kinds(17, 25, 17), ALL[17, 25, 17]))
wrong = variance(17, 25, 18, [other[k] for k in kinds(17, 25, 18)])
row = table(7, 10, 7, ALL[7, 10, 7])[-1]
cut = sum(c * comb(3, x) for x, c in enumerate(differences(row)[:-1])) != row[3]
fine = spread(17, 25, 17, weights(17, 25, 17, 40), lambda a, x: abs(x) * most(variances(17, 25, (7200, 1475))[a][0]), 40)
ok = ok and wrong > 1.02 * variance(17, 25, 18, ALL[17, 25, 18]) and cut and fine > 2 ** 63
print("controls: the weights for 17 signers leave %.2f on 18; without the last difference a weight differs: %s; at 40 bits the bound is 2^%.1f"
      % (wrong, cut, log2(fine)))

print("\n3. format, T of N | seeds held; noises | kB sent: most, mean | kB received: most | the eight signed steps, kB: sent most, mean; received"
      " | record, certificate | store in kB: all sets; for each listed set | MB hashed into roots | additions of lines for all sets of T, against direct sums")
for name, _, (l, k), cells in FORMATS[:2]:
    for t, n in cells:
        m, polys = n - t + 1, k + recentred(t, n) * (l + k)
        held, deals, opening = comb(n - 1, m - 1), dealt(n, m), 736 * polys + 32
        fixed = (n - 1) * (KEM + 96)
        sent = [192 + fixed + 32 * (m - 1) * x + opening + SIGNATURE for x in deals]
        got = [192 * n + fixed + 32 * (held - x) + n * (opening + SIGNATURE) for x in deals]
        least = [32 * (m - 1) * comb(n - 1 - i, m - 1) for i in range(n)]
        eight = [64 + (n - 1) * KEM + x + 64 * held + 32 + 64 + opening + 8 * SIGNATURE for x in least]
        work = sum(additions(n - 1, a) + lines(n - 1, a) for a in range(m)) + additions(n - 1, m - 1)
        # A seed enters the root of each group inside its holder set, and each root also reads sid and its set, 72 bytes.
        print("%s, %d of %d | %d; %d | %.1f, %.1f | %.1f | %.0f, %.0f; %.0f | %d, %d | %.1f; %.1f | %.2f | %.3g, %.3g" % (
            name[:2], t, n, held, lines(n - 1, m - 2), max(sent) / 1e3, sum(sent) / n / 1e3, max(got) / 1e3, max(eight) / 1e3,
            sum(eight) / n / 1e3, sum(eight) / 1e3, 288 + 736 * polys, n * SIGNATURE, 32 * (held + 1) / 1e3, 2 * 736 * (l + k) / 1e3,
            (32 * held * 2 ** (m - 1) + 72 * lines(n - 1, m - 1)) / 1e6, work, held * lines(n - 1, m - 1)))

print("\n4. T of N | encapsulations for each run | log2 of the terms with no advantage, at Q_h = 2^128 and R_0 = 2^20: here; the eight steps")
for t, n in ROWS:
    m, q, r = n - t + 1, 2.0 ** 128, 2.0 ** 20
    here = (r * m * (m - 1) * 2.0 ** -174 + q * 2.0 ** -255 + q * q * 2.0 ** -511 + n ** 3 * r * r * 2.0 ** -256
            + n * (r + 1) * q * 2.0 ** -512 + (n * (r + 1)) ** 2 * 2.0 ** -512)
    there = r * n * n * 2.0 ** -174 + (r * n) ** 2 * 2.0 ** -257 + q * q * 2.0 ** -512 + r * (2 ** m + 2 * m * m + m) * q * 2.0 ** -256
    ok = ok and here < there
    print("%d of %d | %d | %.1f; %.1f" % (t, n, m * (m - 1), log2(here), log2(there)))
print("\n5. format, T of N | log2 Lambda_grid at the real variances; at the integers | log2 of the Renyi form at the integers | control at half the noise of u_0")
base = {}
exec(Path(__file__).with_name("glaze_key.py").read_text().split('\nprint("T of N')[0], base)
for name, widths, (l, k), cells in FORMATS:
    for t, n in cells:
        m, real = n - t + 1, base["grid_step"](t, n, name)

        def maps(own):
            out = []
            for p, sigma0 in enumerate(real["sigma0"]):
                v = [x[p] / 2 ** 16 for x in variances(t, n, widths)]
                given = [(1, v[g - 1], comb(m, g)) for g in range(1, m)] + [(1, own * m * x, 1) for x in v[m:]]
                plain = base["gt"].Map(v[m - 1], given)
                out.append(plain.star > sigma0 ** 2 and base["gt"].Map(v[m - 1], given, sqrt((plain.star - sigma0 ** 2) / plain.gap)))
            return out

        here = maps(1)
        grid = 256 * (l * here[0].printed + k * here[1].printed)
        renyi = 256 * sum(c * base["renyi"](x)[0] for c, x in zip((l, k), here)) if l == 7 else None
        void = not all(maps(0.5)) if recentred(t, n) else None
        ok = ok and abs(log2(grid / real["grid"])) < 0.005 and (renyi is None or renyi < 2 ** -7.5) and void is not False
        ok = ok and (l == 5 or grid <= (1.38 if widths[1] == 663 else 2 ** -14.6))
        print("%s, %d of %d | %.3f; %.3f | %s | %s" % (name, t, n, log2(real["grid"]), log2(grid), "%.2f" % log2(renyi) if renyi else "not used",
                                                      "the hidden variance falls under the premise's" if void else "none"))
print("all bounds and controls hold" if ok else "A BOUND OR A CONTROL FAILS")
