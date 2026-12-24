"""The keys from seeds of proofs/glaze-block-keys.md: Lemma 2, the rests, the samplers and the counts (Tables 2 and 3).

Run: python3 block_keys_key.py   (about three minutes on four cores)
1. The hidden variance for each type of coalition, by symmetry and from matrices over single pieces and groups, and the factor of Lemma 2.
2. The kinds of rest. 3. A brute force over all pieces, noises, coalitions and signer sets at 7 of 10. 4. The step by Poisson summation, against an
exact sum on a small chain of three levels. 5. What exact differences show when the level noises are left out. 6. Rime's sampler at the variances of
the key, and the masks. 7. Seeds, hidden strings, stored bytes and the bytes of key generation, by the count of glaze_key_check.py.
"""
from fractions import Fraction
from math import ceil, exp, lcm, log, log2, pi, sqrt
from multiprocessing import Pool

import group_terms as gt
from _block_keys import *

RHO, SIZES = (1.0, 0.663), (1792, 2048)
theta = lambda top: 2 * sum(exp(-2 * pi * pi * x * x / top) for x in range(1, 30))


def factor(pieces, top):
    """log2 of the logarithm of the factor of Lemma 2 (a), over all coefficients: (1 + e)/(1 - e) for e = (1 + theta)^pieces - 1."""
    if pieces * theta(top) > 0.5:
        return float("inf")
    return log2(2.001 * sum(SIZES) * pieces) + 1 - 2 * pi * pi / top / log(2) + log2(sum(exp(-2 * pi * pi * (x * x - 1) / top) for x in range(1, 30)))


def brute(key, rho):
    """Least and largest hidden variance, the largest rest, and the largest gap between the sum of a set's shares and its level value."""
    block = [range(key.n[0]), range(key.n[0], sum(key.n))]
    pieces = [(i, set(u)) for i, (b, p) in enumerate(key.family) for u in combinations(block[b], p)]
    groups = [(i, set(x), v) for i, (b, _) in enumerate(key.family) for g, v in key.nu[i].items() for x in combinations(block[b], g)]
    h, sd = len(pieces), np.sqrt([key.alpha[i] for i, _ in pieces] + [(NOISE * STEP / rho) ** 2] * len(pieces) + [v for *_, v in groups])
    unit = np.eye(len(sd))
    estimates = [unit[2 * h + e] + sum(unit[x] for x, (j, u) in enumerate(pieces) if j == i and not u & g) for e, (i, g, _) in enumerate(groups)]
    at = lambda a, x: key.weight[a, pieces[x][0]] / 256 * unit[x] + (lambda b, p: p + 1 == key.size(b, key.levels[a]))(*key.family[pieces[x][0]]) * unit[h + x]
    value = [sum(at(a, x) for x in range(h)) for a in range(len(key.levels))]
    holds = lambda i, x: i in block[key.family[pieces[x][0]][0]] and i not in pieces[x][1]

    def left(v, rows):
        m = np.array(rows) * sd
        _, s, vt = np.linalg.svd(m / np.linalg.norm(m, axis=1)[:, None], full_matrices=False)
        r = v * sd - vt[s > 1e-11].T @ (vt[s > 1e-11] @ (v * sd))
        return r @ r

    hidden = [left(value[0], estimates + [v - value[0] for v in value[1:]] + [unit[x + y] for x in range(h) if any(holds(i, x) for i in j) for y in (0, h)])
              for j in combinations(range(sum(key.n)), key.t - 1)]
    first, whole = set(range(3)) | set(range(key.n[0], key.n[0] + 3)), range(sum(key.n))  # a coalition of the middle type, and all parties sign
    known = estimates + [v - value[0] for v in value[1:]] + [unit[x + y] for x in range(h) if any(holds(i, x) for i in first) for y in (0, h)]
    part = lambda i, a: sum(at(a, x) / sum(holds(y, x) for y in whole) for x in range(h) if holds(i, x))
    honest, listed, top = [i for i in whole if i not in first], key.levels.index(key.all_sign(rho)[0]), [key.place(b, key.n[b]) for b in (0, 1)]
    shown = lambda pick: min(left(sum(part(i, a) for i, a in zip(honest, pick)) - x * value[0], known) for x in (0, 1, 2))
    mixed = max(shown((3, 3, 0, 0)), shown((2, 2, 2, 2))), shown((2, 3, 1, 1)), left(value[0], known + [sum(part(i, listed) - part(i, top[i >= key.n[0]]) for i in honest)])
    rest = gap = 0
    for s in combinations(range(sum(key.n)), key.t):
        a = key.levels.index(sum(i < key.n[0] for i in s))
        share = {i: sum(at(a, x) / sum(holds(y, x) for y in s) for x in range(h) if holds(i, x)) for i in s}
        gap = max(gap, abs(sum(share.values()) - value[a]).max())
        rest = max(rest, *(left(share[i], [e for e, (_, g, _) in zip(estimates, groups) if i in g]) for i in s))
    return min(hidden), max(hidden), rest, gap, mixed


def chain(r):
    """Three levels, three integer pieces of variance 9, weights in quarters and level noises of deviation r on the quarters. The largest log-ratio
    of the true mass of the first level, given two differences, to the Gaussian of Lemma 2, and the lemma's bound."""
    c, g, worst = np.array([[1, 0, 0], [0.5, 1, 0], [0.25, 0.75, 1]]), np.arange(-40, 41.0), 0
    xi = 9 * c @ c.T + r * r * np.eye(3)
    weight, a = np.linalg.solve(xi, np.ones(3)), np.arange(-24, 25) / 4
    prior, noise = np.exp(-g * g / 18), lambda x: np.exp(-x * x / (2 * r * r))
    for d in ((0, 0, 0), (0, 0.25, -0.5), (0, 1.75, 3.25)):
        third = lambda x: (prior * noise(x + d[2] - (g[:, None] / 4 + 0.75 * g[None, :])[:, :, None] - g)).sum(2)
        true = np.array([prior * noise(x - g) @ ((prior * noise(x + d[1] - g[:, None] / 2 - g)) * third(x)).sum(1) for x in a])
        model = np.exp(-(a + weight @ d / weight.sum()) ** 2 * weight.sum() / 2)
        ratio = np.log(true / model)
        worst = max(worst, ratio.max() - ratio.min())
    e = (1 + theta(np.linalg.eigvalsh(np.eye(3) / 9 + c.T @ c / r ** 2).max())) ** 3 - 1
    return worst, log((1 + e) / (1 - e)) if e < 1 else float("inf")


def modulus(key, j):
    """With no level noise each hidden total of a family is a known value plus x times the key, and lies on the grid: the largest denominator of 2^10 x."""
    best = 1
    for b in (0, 1):
        x = {}
        for p in range(key.corrupt(b, j), key.n[b]):
            a = key.place(b, p + 1)
            x[key.family.index((b, p))] = 1 - sum(Fraction(int(key.weight[a, i]), 256) * y for i, y in x.items())
            best = max(best, *((1024 * y).denominator for y in x.values()))
    return best


def steps(v, rho):
    return ceil(Fraction(str(v)) * Fraction(str(rho)) ** 2 * 2 ** 20)


def generation(key, differences):
    """The opening, and the bytes that each party sends in key generation."""
    n, opening = sum(key.n), sum(SIZES) * 18 // 8 + SIZES[1] * 23 // 8 + differences + 32
    dealt = lambda b, r: sum((key.n[b] - p - 1) * comb(key.n[b] - 1 - r, p - r) for block, p in key.family if block == b and p >= r)
    return opening, [64 + 1568 * (n - 1) + 32 * (dealt(b, r) + n - 1 - r - b * key.n[0]) + 64 * (key.held(b)[0] + n - 1) + 32 + 64 + opening + 8 * 4627
                     for b in range(len(key.n)) for r in range(key.n[b])]


def one_block(n, p):
    """Replicated pieces as a key on one block, with groups of each size under n - p."""
    key = Key.__new__(Key)
    key.n, key.family, key.nu = (n,), [(0, p)], [dict.fromkeys(range(1, n - p))]
    return key


def divergence(v):
    return gt.divergence((v, 1, 0))[0]


if __name__ == "__main__":
    ok = True
    print("1. T of N, type j | hidden pieces; group noises; least count of level noises | sigma_*^2 / rho^2 at rho = 1.0 and 0.663; from the matrices"
          " | largest eigenvalue in steps")
    most = {}
    for (t, n), key in KEYS.items():
        rows = [(j, *key.explicit(j, RHO[0]), key.explicit(j, RHO[1])[3]) for j in key.types]
        for j, pieces, groups, direct, top1, top2 in rows:
            ok = ok and 1 <= key.hidden(j, RHO[0]) <= key.hidden(j, RHO[1]) and abs(direct / key.hidden(j, RHO[0]) - 1) < 1e-9 and key.unseen(j)[1].min() >= 1
            print("  %d of %d, %d | %d; %d; %d | %.4f, %.4f; %.4f | %.4f" % (t, n, j, pieces, groups, key.unseen(j)[1].min(), key.hidden(j, RHO[0]),
                                                                          key.hidden(j, RHO[1]), direct, max(top1, top2)))
        most[t, n] = max(r[1] for r in rows), max(r[2] for r in rows), max(max(r[4:]) for r in rows)
        narrow = max(key.explicit(j, RHO[1], 2)[3] for j in key.types)
        halved = min(key.scaled(noises=0.5).hidden(j, RHO[0]) for j in key.types)
        ok = ok and factor(most[t, n][0], most[t, n][2]) <= -130 < -40 < factor(most[t, n][0], narrow) and halved < 0.9
        print("  log2 of the logarithm of the factor %.1f; controls: level noises of 2 steps %.1f, halved noises on the estimates leave %.2f"
              % (factor(most[t, n][0], most[t, n][2]), factor(most[t, n][0], narrow), halved))

    print("2. T of N | kinds; rests of the key | least and largest variance of a rest at rho = 1.0; at 0.663 | largest share with no estimate"
          " | all sign: level, variances | deviation over rho of the lowest level; of the widest | scale of a rest")
    for (t, n), key in KEYS.items():
        one, two = ([v for v, _ in key.kinds(r)] for r in RHO)
        bare = max(key.scaled(noises=1e12).rest(b, k, RHO[1])[0] for k in key.levels for b in (0, 1))
        level, both = key.all_sign(RHO[1])
        spread, holders = np.sqrt(np.diag(key.spread())), max(key.n[b] - p for b, p in key.family)
        ok = ok and sum(c for _, c in key.kinds(1)) == sum(x * y for x, y in zip(key.n, parts(key.n, t))) and max(two) > optimum(key.n, t)[0]
        print("  %d of %d | %d; %s | %.3f, %.3f; %.3f, %.3f | %.1f | %d, %.3f, %.3f | %.0f; %.0f | 2^18 times %d"
              % (t, n, len(one), f"{sum(c for _, c in key.kinds(1)):,}", min(one), max(one), min(two), max(two), bare, level, *both, spread[0], spread.max(),
                 lcm(*range(1, holders + 1))))
    key = KEYS[17, 25]
    print("  at 17 of 25 the level noises add at most %.2f%% to the variance of a rest"
          % (100 * max(key.rest(b, k, RHO[1])[0] / key.rest(b, k, 1e9)[0] - 1 for k in key.levels for b in (0, 1))))
    grow = [sqrt(1 + 60 * (88.3 * r) ** 2 / d ** 2) - 1 for r, d in zip(RHO, (105000, 21500))]
    print("  at 17 of 25 the key widens the two least deviations of its rows by %.4f%% and %.4f%%" % tuple(100 * x for x in grow))

    key = KEYS[7, 10]
    low, high, rest, gap, mixed = brute(key, RHO[1])
    model = [key.hidden(j, RHO[1]) for j in key.types], max(v for v, _ in key.kinds(RHO[1]))
    spoilt = brute(key.scaled(noises=0.5), RHO[1])[0]
    ok = ok and abs(low - min(model[0])) + abs(high - max(model[0])) + abs(rest - model[1]) < 1e-6 and gap < 1e-12 and spoilt < 0.9
    print("3. 7 of 10 by brute force: hidden %.4f to %.4f (model %.4f to %.4f), largest rest %.4f (%.4f), shares sum to their level: %s; control, halved noises: %.2f"
          % (low, high, min(model[0]), max(model[0]), rest, model[1], gap < 1e-12, spoilt))
    ok = ok and mixed[0] < 1e-12 and mixed[1] > 0.1 and mixed[2] < 1e-6
    print("   all ten sign on mixed levels. New variance shown with one level in each block: %s; with two levels in a block: %.2f. Hidden variance left by"
          " shares at the listed level beside the rests of a whole block: %.4f" % ("none" if mixed[0] < 1e-12 else mixed[0], *mixed[1:]))

    found = [chain(r) for r in (1.0, 0.8, 0.25)]
    ok = ok and all(x <= y for x, y in found) and found[0][0] > 1e-12 and found[2][0] > 1
    print("4. Deviation of the level noise | spread of the log-ratio | bound: " + "; ".join("%.2f | %.1e | %.1e" % (r, *x) for r, x in zip((1.0, 0.8, 0.25), found)))

    print("5. No level noise: log2 of the modulus to which the differences and the fraction fix the key, by type")
    for (t, n), key in KEYS.items():
        print("  %d of %d: %s" % (t, n, " ".join("%d" % log2(modulus(key, j)) for j in key.types)))
    ok = ok and min(modulus(KEYS[17, 25], j) for j in KEYS[17, 25].types) >= 2 ** 15

    print("6. T of N | variances in squared steps, least and largest | log2 of the sampler's largest divergence | vectors made exact, at most"
          " | log2 of their price at the worst type; of the masks; of both")
    level = (256 * NOISE) ** 2
    wanted = sorted({level} | {steps(v, r) for key in KEYS.values() for r in RHO for v in key.alpha + [x for nu in key.nu for x in nu.values()]})
    with Pool(4) as pool:
        bits = dict(zip(wanted, pool.map(divergence, wanted, 1)))
    vector = lambda a, b: SIZES[0] * 2.0 ** bits[a] + SIZES[1] * 2.0 ** bits[b] + 2.0 ** -118.1
    for (t, n), key in KEYS.items():
        def cost(j):
            out = 0
            for c, alpha, nu, (b, p) in zip(key.unseen(j)[0], key.alpha, key.nu, key.family):
                out += c * (vector(*(steps(alpha, r) for r in RHO)) + vector(level, level))
                out += sum(comb(key.n[b] - key.corrupt(b, j), g) * vector(*(steps(x, r) for r in RHO)) for g, x in nu.items() if c)
            return out
        mine = {level} | {steps(v, r) for r in RHO for v in key.alpha + [x for nu in key.nu for x in nu.values()]}
        draws, masks = max(map(cost, key.types)), comb(n - t + 1, 2) * (SIZES[1] + (len(key.levels) - 1) * SIZES[0]) * 2.0 ** -105.1
        ok = ok and draws + masks <= 2.0 ** -71.5
        print("  %d of %d | %.2g, %.2g | %.1f | %d | %.1f; %.1f; %.1f" % (t, n, min(mine), max(mine), max(bits[v] for v in mine), 2 * most[t, n][0] + most[t, n][1],
                                                                      log2(draws), log2(masks), log2(draws + masks)))
    spoilt = gt.divergence((level, 1, 2 ** 70))[0]
    ok = ok and spoilt > -60
    print("  control, a spoiled sampler: 2^%.1f" % spoilt)

    print("7. T of N | seeds of pieces, noise keys at a party of each block | MB: seeds and keys; kappa | vectors read for one set, at most | hidden strings:"
          " dealt, key generation | opening in bytes | MB sent, mean and busiest; received | all draws at 4 bytes, MB | public differences, kB")
    for (t, n), key in KEYS.items():
        m, held = n - t + 1, [key.held(b) for b in (0, 1)]
        read = max(sum(comb(key.n[b] - 1, p) * (1 + (p + 1 == key.size(b, k))) + sum(comb(key.n[b] - 1, g - 1) for g in key.nu[i])
                       for i, (block, p) in enumerate(key.family) if block == b and key.weight[a, i]) for a, k in enumerate(key.levels) for b in (0, 1))
        differences = (len(key.levels) - 1) * SIZES[0] * 23 // 8
        opening, sent = generation(key, differences)
        strings = 1 + most[t, n][0] + most[t, n][1], 3 * m + 5 * comb(m, 2) + most[t, n][0] + most[t, n][1]
        ok = ok and max(strings) < 2 ** 11 and opening - differences == generation(one_block(n, t - 1), 0)[0]
        print("  %d of %d | %s | %.3f; %.2f | %s | %d, %d | %s | %.2f, %.2f; %.1f | %.0f | %.0f"
              % (t, n, "; ".join("%d, %d" % x for x in held), 32 * (sum(held[1]) + n - 1) / 1e6, 256 * held[1][0] / 1e6, f"{read:,}", *strings, f"{opening:,}",
                 np.mean(sent) / 1e6, max(sent) / 1e6, sum(sent) / 1e6, (2 * held[1][0] + held[1][1]) * sum(SIZES) * 4 / 1e6, differences / 1e3))
    (whole, other), held = (generation(one_block(25, p), 0)[1] for p in (16, 15)), one_block(25, 16).held(0)
    meets = lambda x: abs(np.mean(x) / 68.08e6 - 1) < 1e-4 and abs(max(x) / 235.44e6 - 1) < 1e-4  # the figures of glaze_key_check.py
    ok = ok and meets(whole) and not meets(other) and held == (735471, 536155)
    print("  check, the same count on replicated pieces at 17 of 25: %.0f MB sent, %.0f received, %.1f MB of seeds and keys, %.0f of kappa, %s vectors for one set;"
          " control, at 16 of 25: %.0f MB sent" % (np.mean(whole) / 1e6, sum(whole) / 1e6, 32 * sum(held) / 1e6, 256 * held[0] / 1e6, f"{sum(held):,}", np.mean(other) / 1e6))
    print("all checks and controls hold" if ok else "FAILED")
