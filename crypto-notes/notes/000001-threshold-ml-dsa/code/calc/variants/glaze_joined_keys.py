"""The figures of proofs/glaze-joined-keys.md: the key on the grid 2^-6 Z, its stages, ranges and rates.

Run: python3 glaze_joined_keys.py   (under a minute)
1. Stages: the variance of the hidden sum after each fall, for a dealt key and for version 4 (a fall shows first the party's
   part of the centre noise, then its pieces), the weights, the least variance V of a draw, the premise and Lambda_emb.
   Controls: whole matrices at 7 of 10 in random orders; with one group left out the variance reads the order; on the
   integers the premise is void; the last stage returns one over the budget.
2. Ranges: the sampler's bits, the largest draw, sums, the bar on a rest and the centre. Control: the grid 2^-10 breaks a word.
3. The sampler's divergence at all variances on the grid. 4. The factor for failed checks, with rests taken as normal, from
   single parties, pairs and triples. Controls: correlations from listed weights at 7 of 10, a plain sum over all triples of
   sets there, three normal numbers under the bound, and the factor from pairs alone.
"""
import sys
from fractions import Fraction
from importlib import import_module
from itertools import combinations, product
from math import comb, exp, factorial, lcm, log, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.stats import norm

import group_terms as gt

kg = {}
exec(Path(__file__).with_name("glaze_keygen.py").read_text().split("ALL = {")[0], kg)
rime = import_module("sampler")  # Rime's, on the path that group_terms sets
ladder, masses = rime.ladder, rime.weights

G, CHI, ROUND = 6, 2, 2
KEYS = [("87, (0.7, 0.45)", (700, 450), (7, 8)), ("87, (1.0, 0.663)", (1000, 663), (7, 8)), ("65, (7.2, 1.475)", (7200, 1475), (5, 6))]
SIZES = {(7, 10): [7], (13, 19): [13, 19], (17, 25): [17, 25]}
RATE = {0: 0.015, 1: 0.005}  # the union bounds of the rows, for sets of T and for all parties
PRICED = {(700, 450): (0.6994, 0.4490), (1000, 663): (0.9997, 0.6624), (7200, 1475): (7.2, 1.475)}  # the deviations that the text prints
failed = []
need = lambda ok, what: failed.extend([] if ok else [what])
theta = lambda x: 2 * exp(-2 * pi * pi * float(x)) * (1 + 1e-9)
ch = lambda n, k: comb(n, k) if 0 <= k <= n else 0


def steps(t, n, widths, g=G):
    """Variances in squared steps: noises of groups of 1 to m - 1, the piece, a party's part of the centre noise, the dealer's."""
    v = [[Fraction(x * 4 ** g, 2 ** 16) for x in pair] for pair in kg["variances"](t, n, widths)]
    return v + ([[(n - t + 1) * x for x in v[-1]]] if kg["recentred"](t, n) else [])


def left(n, m, v, k, centre):
    """The variance of the hidden sum when k parties have shown their pieces, and the weight of one shown piece."""
    more = 1 / centre if centre else 0
    var = 1 / (Fraction(1, comb(n - k, m) * v[m - 1]) + sum(Fraction(comb(m, s) ** 2, comb(n - k, s) * v[s - 1]) for s in range(1, m)) + more)
    return var, 1 - var * (sum(Fraction(comb(m, s) * comb(m - 1, s), comb(n - k, s) * v[s - 1]) for s in range(1, m)) + more)


def stages(t, n, v, own, dealt):
    """The list of (variance, size of the weight of what the step shows), from the stage with no fall."""
    m, out = n - t + 1, []
    centre = lambda k: None if own is None else (m * own if dealt else (n - k) * own)
    out.append((left(n, m, v, 0, centre(0))[0], None))
    for k in range(1, t):
        if own is not None and not dealt:
            var = left(n, m, v, k - 1, centre(k))[0]
            out.append((var, var / centre(k)))
        out.append(left(n, m, v, k, centre(k)))
    return out


def least(st, chi):
    end = st[-1][0]
    return [(x[0] - y[0]) * (y[0] - end + chi) / (y[1] ** 2 * (x[0] - end + chi)) for x, y in zip(st, st[1:])]


def whole(t, n, v, own, order, drop=False):
    """The same from the precision matrix of all pieces and parts of the centre noise."""
    m = n - t + 1
    held = list(map(set, combinations(range(n), m)))
    groups = [(set(x), float(v[s - 1])) for s in range(1, m) for x in combinations(range(n), s)][int(drop):]
    P, w = np.array([[a <= b for b in held] for a, _ in groups], float), np.array([x for _, x in groups])
    out, before = [], None
    for k, half in [(0, 0)] + [x for j in range(1, len(order) + 1) for x in ((j - 1, 1), (j, 0))]:
        hid = np.array([not b & set(order[:k]) for b in held])
        centre = float(own) * (n - k - half)
        prec = np.eye(hid.sum()) / float(v[m - 1]) + (P[:, hid].T / w) @ P[:, hid] + 1 / centre
        one = np.linalg.solve(prec, np.ones(hid.sum()))
        gain, last = one @ P[:, hid].T / w, one.sum() / centre
        out.append((one.sum(), None if before is None else np.array([last]) if half else 1 - gain @ P[:, before & ~hid] - last))
        before = hid
    return out


def largest(v):
    top, den = v.numerator, v.denominator
    m, n = ladder(top, den), masses(top, den)
    return max(y for y in range(256) if n[y]) * 2 ** len(m) + sum(k * 2 ** l for l, k in enumerate(m)) // 2, sum(m), len(m)


def correlations(t, n, s1, s2):
    m, d = n - t + 1, lcm(*range(1, n - t + 2))
    alpha, noise = kg["read"](kg["ROWS"][t, n])
    var = [float(x) for x in noise + [alpha]]
    w1, w2 = ([[x / (d << 30) for x in r] for r in kg["table"](t, n, s, kg["weights"](t, n, s))] for s in (s1, s2))
    scale = sqrt(float(kg["variance"](t, n, s1, kg["weights"](t, n, s1)) * kg["variance"](t, n, s2, kg["weights"](t, n, s2))))
    out = {}
    for i_in, j_in, both in product((0, 1), (0, 1), range(n - 1)):
        c = (both, s1 - 1 - j_in - both, s2 - 1 - i_in - both, n - 2 - (s1 + s2 - 2 - i_in - j_in - both))
        if min(c) >= 0:
            cov = sum(ch(c[0], x) * ch(c[1], y) * ch(c[2], z) * ch(c[3], a - 1 - x - y - z) * var[a] * w1[a][1 - j_in + a - 1 - x - y] * w2[a][1 - i_in + a - 1 - x - z]
                      for a in range(1, m) for x, y, z in product(range(a), repeat=3) if ch(c[0], x) * ch(c[1], y) * ch(c[2], z) * ch(c[3], a - 1 - x - y - z))
            out[i_in, j_in, both] = cov / scale, factorial(n - 2) // (factorial(c[0]) * factorial(c[1]) * factorial(c[2]) * factorial(c[3]))
    return out


def joint(t, n, sizes):
    """Bounds on the chance that one, two and three given parties fail, and the count of triples of sets."""
    rate = {s: RATE[int(s == n)] / (s * comb(n, s)) for s in sizes}
    cor = {(a, b): correlations(t, n, a, b) for a in sizes for b in sizes}
    one = sum(rate[s] * comb(n - 1, s - 1) for s in sizes)
    two = sum(c * (rate[a] * rate[b]) ** (1 / (1 + r)) for (a, b), x in cor.items() for r, c in x.values())
    three = count = 0
    for s in product(sizes, repeat=3):
        for bits in product((0, 1), repeat=6):  # idle[a][b]: party b is idle in the set of party a
            idle = [[0, bits[0], bits[1]], [bits[2], 0, bits[3]], [bits[4], bits[5], 0]]
            free = [n - s[a] - sum(idle[a]) for a in range(3)]
            if min(free) < 0:
                continue
            for x, p01, p02, p12 in product(range(min(free) + 1), range(min(free[:2]) + 1), range(min(free[0], free[2]) + 1), range(min(free[1:]) + 1)):
                cells = [x, p01, p02, p12, free[0] - x - p01 - p02, free[1] - x - p01 - p12, free[2] - x - p02 - p12]
                rest = n - 3 - sum(cells)
                if min(cells) < 0 or rest < 0:
                    continue
                ways = factorial(n - 3) // factorial(rest)
                for c in cells:
                    ways //= factorial(c)
                r = {}
                for a, b, c, alone in ((0, 1, 2, cells[6]), (0, 2, 1, cells[5]), (1, 2, 0, cells[4])):
                    both = rest + alone + (1 - idle[a][c]) * (1 - idle[b][c])
                    r[a, b] = r[b, a] = cor[s[a], s[b]][1 - idle[b][a], 1 - idle[a][b], both][0]
                three += ways * exp(sum(log(rate[s[a]]) / (1 + sum(r[a, b] for b in range(3) if b != a)) for a in range(3)))
                count += ways
    top = max(r for x in cor.values() for r, _ in x.values())
    need(min(r for x in cor.values() for r, _ in x.values()) > 0 and count == sum(comb(n - 1, s - 1) for s in sizes) ** 3, "the count of triples")
    return one, two, three, top, rate


def listed(t, n):
    """The weights of all rests of parties 0, 1 and 2 on all draws, times deviations, as unit rows."""
    m, d = n - t + 1, lcm(*range(1, n - t + 2))
    alpha, noise = kg["read"](kg["ROWS"][t, n])
    w = kg["table"](t, n, t, kg["weights"](t, n, t))
    draws = [set(x) for s in range(1, m + 1) for x in combinations(range(n), s)]
    out = []
    for i in range(3):
        rows = np.array([[sqrt((noise + [alpha])[len(x) - 1]) * w[len(x) - 1][len(x - set(a))] if i in x else 0.0 for x in draws] for a in combinations(range(n), t) if i in a])
        out.append(rows / np.linalg.norm(rows, axis=1, keepdims=True))
    return out


if __name__ == "__main__":
    print("1. key, T of N, kind | deviation of the hidden sum in part 2 at no fall; at T - 1, in steps | weight of a piece at the first and last fall | least V | v_0 | premise: deviations | log2 Lambda_emb; work")
    for name, widths, (l, k) in KEYS:
        for (t, n), dealt in product(SIZES, (True, False)):
            m, v, row = n - t + 1, steps(t, n, widths), []
            for p in (0, 1):
                part, own = [x[p] for x in v[:m]], v[m][p] if v[m:] else None
                st = stages(t, n, part, own, dealt)
                V, end = least(st, CHI), st[-1][0]
                budget = sum(comb(m, s) / part[s - 1] for s in range(1, m)) + 1 / part[m - 1] + (1 / (m * own) if own else 0)
                small = min([end / 2] + ([own / 2] if own and not dealt else []))
                cost = 256 * (l, k)[p] * (4 * (comb(n, m) + n) * theta(small) + sum(map(theta, V)) + theta(ROUND) + theta(end))
                row.append((st, min(V), end, sqrt((end - CHI - ROUND) / 4 ** G), cost))
                need(end * budget == 1 and all(x[0] > y[0] and 0 < y[1] < 1 for x, y in zip(st, st[1:])) and row[p][3] > PRICED[widths][p], "the stages of %s, %d of %d" % (name, t, n))
            groups = sum(comb(n, s) for s in range(1, m)) + 2
            work = log2(sum((comb(n - j, m - 1) + 1) * (2 * groups ** 2 + 256 * (l + k) * groups) for j in range(1, t)))
            st, emb = row[1][0], row[0][4] + row[1][4]
            first = st[2 if v[m:] and not dealt else 1][1]
            print("%s, %d of %d, %s | %.0f; %.2f | %.3f; %.3f | %.2f | %.0f | %.5f, %.5f | %.1f; %.1f" % (name, t, n, "dealt" if dealt else "version 4", sqrt(st[0][0]), sqrt(st[-1][0]),
                  first, st[-1][1], min(row[0][1], row[1][1]), row[1][2], row[0][3], row[1][3], log2(emb), work))
            need(emb < 2 ** -44 and min(row[0][1], row[1][1]) > 4, "Lambda_emb")
    v = [x[1] for x in steps(7, 10, (700, 450))]
    own, rng = Fraction(100 * 2025 * 4 ** G, 4 * 10000), np.random.default_rng(1)
    v = [x * Fraction(101, 100) for x in v]
    st = stages(7, 10, v, own, False)
    for _ in range(2):
        got = whole(7, 10, v, own, list(rng.permutation(10)[:6]))
        need(all(abs(a[0] / float(b[0]) - 1) < 1e-8 for a, b in zip(got, st)) and all(abs(a[1] - float(b[1])).max() < 1e-8 for a, b in zip(got[1:], st[1:])), "the matrices")
    one, other = whole(7, 10, v, own, [0], True), whole(7, 10, v, own, [9], True)
    plain = steps(17, 25, (700, 450), 0)
    end = stages(17, 25, [x[1] for x in plain[:9]], plain[9][1], True)[-1][0]
    need(abs(one[2][0] / other[2][0] - 1) > 1e-5 and end < CHI + ROUND, "the controls of part 1")
    print("whole matrices agree at 7 of 10 with a centre noise; controls: with one group left out the variance reads who falls; on the integers %.3f is left for %d" % (end, CHI + ROUND))

    print("\n2. key, T of N | bits of a string, of its room | levels | largest draw | log2: sum of a level; Y; a scaled share; part of the centre | a rest that passes, log2 of an entry and of the squared length")
    joined = import_module("_glaze_joined")
    for name, widths, (l, k) in KEYS:
        for t, n in SIZES:
            m, v = n - t + 1, steps(t, n, widths)
            big, lanes, d = [[largest(x) for x in pair] for pair in v], 4 * (l + k), lcm(*range(1, m + 1))
            bits, top = max(48 * lanes + 177 + 4 * (l * a[1] + k * b[1]) for a, b in big), [max(a[0], b[0]) for a, b in big]
            level = max(top[a] * comb(n - 1, a) for a in range(m))
            y = max(kg["spread"](t, n, s, kg["weights"](t, n, s), lambda a, x: abs(x) * top[a]) for s in SIZES[t, n])
            share, part = d * top[m - 1] * comb(n - 1, m - 1), top[m - 1] * max(kg["dealt"](n, m)) + (top[m] if v[m:] else 0)
            rows = [r for r in joined.ROWS + joined.NARROWER if (r.t, r.n, tuple(r.widths)) == (t, n, widths)]
            square = max(float(max(r.variances)) * (64 * d * r.big_b) ** 2 / r.fmt.tau for r in rows)
            print("%s, %d of %d | %d, %d | %d, %d | %d | %.1f; %.1f; %.1f; %.1f | %.1f, %.1f" % (name, t, n, bits, 1088 * (lanes // 8), max(a[2] for a, _ in big), max(b[2] for _, b in big),
                  max(top), log2(level), log2(y), log2(share), log2(part), log2(square) / 2, log2(square)))
            need(bits <= 1088 * (lanes // 8) and max(b[2] for _, b in big) <= 10 and max(top) < 2 ** (15 if l == 7 else 18) and level < 2 ** 35 and y < 2 ** 60 - 2 ** 29
                 and share < 2 ** 47 and square < 2 ** 54 and rows and (64 * d) % 1048573, "the ranges of %s, %d of %d" % (name, t, n))
    words = 1792 * 2 ** 54, 1792 * 2 ** 54 * 2 ** 64 * 300, (64 * 2520) ** 2 * 12 * 135000 ** 2
    need(all(x < 2 ** b for x, b in zip(words, (65, 138, 73))) and all(12 * r.signers <= 300 and max(r.dev1, r.dev2, r.dev0) <= 135000 for r in joined.ROWS + joined.NARROWER), "the words of step 1")
    print("log2 of the sums, products and divisors of step 1 of the check: %.1f, %.1f, %.1f" % tuple(map(log2, words)))
    fine = kg["spread"](17, 25, 17, kg["weights"](17, 25, 17), lambda a, x: abs(x) * 12 * sqrt(steps(17, 25, (7200, 1475), 10)[a][0]))
    need(fine > 2 ** 63, "the control of part 2")
    print("control, the grid 2^-10: Y reaches 2^%.1f" % log2(fine))

    print("\n3. key, T of N | log2 of the worst divergence of a value; of all draws of a key")
    jobs = sorted({x for _, w, _ in KEYS for t, n in SIZES for pair in steps(t, n, w) for x in pair}, reverse=True)
    with Pool(4) as pool:
        found = dict(zip(jobs, pool.map(gt.divergence, [(x.numerator, x.denominator, 0) for x in jobs], 1)))
    for name, widths, (l, k) in KEYS:
        for t, n in SIZES:
            m, v = n - t + 1, steps(t, n, widths)
            count = [comb(n, s) for s in range(1, m + 1)] + [n, 1][:len(v) - m]
            total = sum(c * (256 * l * 2 ** found[a][0] + 256 * k * 2 ** found[b][0] + 2 ** -118.1) for c, (a, b) in zip(count, v))
            print("%s, %d of %d | %.1f; %.1f" % (name, t, n, max(found[x][0] for pair in v for x in pair), log2(total)))
            need(total < 2 ** -61, "the sampler")

    print("\n4. T of N, sizes | largest correlation | one, two, three given parties fail | sets of at most T - 1, bits | factor, bits | control, from pairs alone | mean correlation for sets of T; bits from single parties alone")
    for (t, n), sizes in SIZES.items():
        one, two, three, top, rate = joint(t, n, sizes)
        every = sum(comb(n, j) for j in range(t))
        factor, pairs = 1 + n * one + comb(n, 2) * two + (every - 1 - n - comb(n, 2)) * three + every * 2 ** -95, 1 + n * one + (every - 1 - n) * two
        print("%d of %d, %s | %.3f | %.2e, %.2e, %.2e | %d, %.1f | %.3f, %.2f | %.2f | %.3f; %.1f" % (t, n, sizes, top, one, two, three, every, log2(every), factor, log2(factor), pairs,
              sum(r * c for r, c in correlations(t, n, t, t).values()) / comb(n - 1, t - 1) ** 2, log2(1 + one * every)))
        need(factor < 1.2 < pairs or n == 10 and factor < 1.2, "the factor")
        if n == 10:
            a, b, c = listed(t, n)
            r01, r02, r12, cor = a @ b.T, a @ c.T, b @ c.T, correlations(t, n, t, t)
            e = 1 / (1 + r01[:, :, None] + r02[:, None, :]) + 1 / (1 + r01[:, :, None] + r12[None]) + 1 / (1 + r02[:, None, :] + r12[None])
            level = norm.isf(rate[t])
            tail = quad(lambda x: norm.pdf(x) * norm.sf((level - sqrt(top) * x) / sqrt(1 - top)) ** 3, -5, 20, epsabs=0, epsrel=1e-8)[0]
            need(abs(r01.max() / top - 1) < 1e-9 and abs((rate[t] ** e).sum() / three - 1) < 1e-9 and rate[t] ** 3 < tail < rate[t] ** (3 / (1 + 2 * top)), "the controls of part 4")
            print("controls at 7 of 10: the plain sum over all triples of sets gives %.2e; three normal numbers stay at %.2f of the bound" % ((rate[t] ** e).sum(), tail / rate[t] ** (3 / (1 + 2 * top))))

    print("all bounds and controls hold" if not failed else "failed: " + ", ".join(failed))
    sys.exit(bool(failed))
