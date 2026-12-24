"""The keys of proofs/glaze-group-keys.md: factors, exact weights, what stays hidden, samplers and counts (Tables 1 to 3).

Run: python3 group_keys_key.py   (about three minutes on four cores)
1. The factor by the size of a group, with plain weights in closed form and with weights for several signers. 2. The keys: budget, rests, scale and words.
3. A brute force over all copies, coalitions and signer sets at small sizes, with the rules left out one at a time. 4. Lemma 2 on one coefficient, by exact sums.
5. Rime's sampler at the variances of the keys. 6. Seeds, draws and bytes of key generation, by the count of the five rounds, and rough times at the units of _check_units.py, for one table of all copies.
"""
from math import exp, log, log2, pi
from multiprocessing import Pool

import group_terms as gt
from _group_keys import *

RHO, SIZES = (1.0, 0.663), (1792, 2048)
theta = lambda v: 2 * sum(exp(-2 * pi * pi * v * x * x) for x in range(1, 9))


def brute(t, n, h, spoil=None):
    """The least variance that the key keeps against T - 1 parties who see the key less the rests of each set of T or more, and the largest rest."""
    key = Key(t, n, h, min(h, 3))
    sizes = range(t - (spoil == "short"), n + 1)
    weights = {s: key.weights(max(s, t)) for s in sizes}
    name = {"label": lambda z, x, i: (len(z), x), "order": lambda z, x, i: (z, x, i if len(z) > h else 0)}.get(spoil, lambda z, x, i: (z, x))
    place, deviation, holders = {}, [], []
    for a in range(1, key.m + 1):
        for z in combinations(range(n), a):
            for x in windows(z, h):
                for i in x:
                    if name(z, x, i) not in place:
                        place[name(z, x, i)] = len(place)
                        deviation.append(sqrt(key.alpha[a] * (0.5 if spoil == "half" else 1)))
                        holders.append(set(x))

    def vector(copies, i):
        v = np.zeros(len(place))
        for (z, x), w in copies.items():
            v[place[name(z, x, i)]] += float(w) * (-1 if spoil == "sign" and i == 0 else 1)
        return v * deviation

    whole = sum(vector({((i,), (i,)): Fr(1, key.m)}, i) for i in range(n))
    rests = {(i, s): vector(key.rest(i, s, weights[a]), i) for a in sizes for s in combinations(range(n), a) for i in s}
    looks = np.array([whole - sum(rests[i, s] for i in s) for a in sizes for s in combinations(range(n), a)])
    least = 1e9
    for j in combinations(range(n), t - 1):
        hidden = [c for c, x in enumerate(holders) if not x & set(j)]
        _, s, vt = np.linalg.svd(looks[:, hidden], full_matrices=False)
        seen = vt[s > 1e-9 * s.max()]
        left = whole[hidden] - seen.T @ (seen @ whole[hidden])
        least = min(least, left @ left)
    return least, max(r @ r for (_, s), r in rests.items() if len(s) == t), key


def posterior(w, m=3, v=(9.0, 9.0, 9.0, 5.0), reach=60):
    """One coefficient on the integers: m copies of single parties and one more copy, with a_i = round((n_i + psi_i) / m). The spread of the log-ratio of
    the true mass of the key, given the copies less the key and the residues, to the discrete Gaussian of Lemma 2, and the lemma's bound."""
    a, worst = np.arange(-reach, reach + 1), 0
    for o, r in (((0, 0, 0, 0), (0, 0, 0)), ((3, -2, 5, 1), (1, 0, -1)), ((-7, 4, 4, -3), (-1, -1, 1))):
        ratio = []
        for s in range(-6, 7):
            mass = [np.exp(-(m * a + r[i] - o[i] - s) ** 2 / (2 * m * m * w)) for i in range(m)]
            total = mass[0]
            for x in mass[1:]:
                total = np.convolve(total, x)
            prior = -sum((o[k] + s) ** 2 / (2 * v[k]) for k in range(len(v)))
            star = 1 / sum(1 / x for x in v)
            ratio.append(log(total[s + m * reach]) + prior + (s + star * sum(x / y for x, y in zip(o, v))) ** 2 / (2 * star))
        worst = max(worst, max(ratio) - min(ratio))
    e = theta(w / 2)
    return worst, (m - 1) * log((1 + e) / (1 - e)) if e < 1 else float("inf")


def most(v):
    """A bound on the size of a value of Rime's sampler at the variance v."""
    j = 0
    while v > 496 * 4 ** j:
        j += 1
    return 262 * 2 ** j


def generation(n, holders, opening, extra):
    """The most bytes that a party sends and receives in the five rounds, where the member of rank x mod h deals the set at place x."""
    held, fixed, dealt = C(n - 1, holders - 1), (n - 1) * (1568 + 96) + extra, [0] * n
    for x, g in enumerate(combinations(range(n), holders)):
        dealt[g[x % holders]] += 1
    return 192 + fixed + 32 * (holders - 1) * max(dealt) + opening + 4627, 192 * n + fixed + 32 * (held - min(dealt)) + n * (opening + 4627)


def divergence(v):
    return gt.divergence((v, 1, 0))[0]


if __name__ == "__main__":
    ok = True
    print("1. T of N | h: seeds; plain weights; with groups of up to three; copies in a rest; if all N sign")
    for t, n, hs, printed in ((7, 10, (1, 2, 3, 4), 1.86), (13, 19, (1, 2, 3, 4, 5, 7), 2.25), (17, 25, (1, 2, 3, 4, 5, 6, 9), 2.40), (23, 34, (1, 2, 3, 4, 5, 6), None)):
        keys = [KEYS.get((t, n, h)) or Key(t, n, h) for h in hs]
        plain = [Key(t, n, h, 1).variance(t) for h in hs]
        ok = ok and all(0 < x / closed(n - t + 1, h) - 1 < 0.002 for x, h in zip(plain, hs)) and (not printed or abs(keys[-1].variance(t) - printed) < 0.012)
        print("  %d of %d | %s%s" % (t, n, " | ".join("%d: %s; %.2f; %.3f; %s; %.3f" % (k.h, f"{k.counts()[0]:,}", closed(k.m, k.h), k.variance(t), f"{k.counts()[1]:,}",
                                                                                   k.variance(n)) for k in keys), "; Glaze's key prints %.2f" % printed if printed else ""))
    k = KEYS[17, 25, 3]
    print("  17 of 25, h = 3, 17 to 25 signers: " + ", ".join("%.2f" % k.variance(s) for s in range(17, 26)) + "; all 25 on the weights for 17: %.2f" % k.variance(25, k.weights(17)))

    print("2. T of N, h | budget; at the integers less four, in both parts | rest: T sign; all sign | scale D; common denominator over 2^24 D | log2 of the largest"
          " weighted sum | the key's deviation | log2 of the exponents in Lemma 2, over all coefficients, and in Lemma 3")
    for (t, n, h), k in KEYS.items():
        d, both = lcm(*range(1, k.m + 1)), [k.weights(s) for s in (t, n)]
        whole = lcm(*(x.denominator for w in both for x in w.values()))
        over = lcm(whole, 2 ** BITS * d) // (2 ** BITS * d)
        top = max(sum(c * abs(w[p]) * 2 ** BITS * d * lcm(*k.kappa.values()) * most(k.steps(p[0], 1.0)) for p, c, _ in k.terms(s)[1]) for s, w in zip((t, n), both))
        joined = sum(SIZES) * (k.m - 1) * 2.001 * theta(W / 2), sum(SIZES) * (k.counts()[3] + 2 * k.m) * 2.001 * theta(4)
        ok = ok and max(k.budget(r) for r in RHO) <= 1 and top < 2 ** 63 and lcm(*k.kappa.values()) % over == 0 and joined[0] < 2 ** -96 and joined[1] < 2 ** (-89 if n < 30 else -85)
        print("  %d of %d, %d | %.5f; %.5f, %.5f | %.3f; %.3f | %s; %d | %.1f | %.1f | %.1f, %.1f"
              % (t, n, h, k.budget(), *(k.budget(r) for r in RHO), k.variance(t), k.variance(n), f"{d:,}", over, log2(top), sqrt(n * (k.alpha[1] / k.m ** 2 + W + 1 / 12)), *map(log2, joined)))
    GRID_0 = sum(C(9, z) * k.omega[z] / (Fr(ceil(k.alpha[z] * Fr("0.663") ** 2) - 4) / Fr("0.663") ** 2) for k in [KEYS[17, 25, 3]] for z in k.alpha)
    ok = ok and GRID_0 > 1.03
    print("  control, copies on the integers at 17 of 25, h = 3: the budget less four is %.3f" % GRID_0)
    for (t, n, h), k in KEYS.items():
        if n > 10:
            w = k.weights(t)
            print("  %d of %d, %d: weights for one signer, times 2^24 D kappa: %s" % (t, n, h, " ".join(str(w[z, 1] * 2 ** BITS * lcm(*range(1, k.m + 1)) * k.kappa[z]) for z in range(1, 4))))

    print("3. T of N, h | hidden variance; one over the budget | largest rest; model | controls: halved variances; a label with no set; holders who draw apart;"
          " a set one short; one party that reads signs the other way")
    for t, n, h in ((3, 5, 1), (3, 5, 2), (4, 7, 2), (4, 7, 3), (5, 9, 3), (7, 10, 2), (7, 10, 3)):
        least, top, k = brute(t, n, h)
        spoilt = [brute(t, n, h, x)[0] for x in ("half", "label", "order", "short", "sign")]
        ok = ok and abs(least * k.budget() - 1) < 1e-9 and abs(top - k.variance(t)) < 1e-9 and spoilt[0] < 0.51 and spoilt[1] < 1e-9 and spoilt[3] < 1e-9
        ok = ok and (h == 1 or spoilt[2] < 0.8 and spoilt[4] < 0.3)
        print("  %d of %d, %d | %.5f; %.5f | %.4f; %.4f | %.2f; %.2f; %.2f; %.2f; %.2f" % (t, n, h, least, 1 / k.budget(), top, k.variance(t), *spoilt))

    found = [posterior(w) for w in (1.0, 0.5, 0.05)]
    ok = ok and all(x <= y for x, y in found[:2]) and found[0][0] > 1e-12 and found[2][0] > 1
    print("4. Variance of the rounding | spread of the log-ratio | bound: " + "; ".join("%.2f | %.1e | %s" % (w, x, "%.1e" % y if w > 0.1 else "void")
                                                                                     for w, (x, y) in zip((1.0, 0.5, 0.05), found)))

    print("5. T of N, h | variances in squared steps, least and largest | log2 of the sampler's largest divergence | vectors made exact | log2 of their price")
    own = lambda k: k.m ** 2 * W * 4 ** GRID
    wanted = sorted({own(k) for k in KEYS.values()} | {k.steps(z, r) for k in KEYS.values() for z in k.alpha for r in RHO})
    with Pool(4) as pool:
        bits = dict(zip(wanted, pool.map(divergence, wanted, 1)))
    vector = lambda a, b: SIZES[0] * 2.0 ** bits[a] + SIZES[1] * 2.0 ** bits[b] + 2.0 ** -118.1
    for (t, n, h), k in KEYS.items():
        mine = [own(k)] + [k.steps(z, r) for z in k.alpha for r in RHO]
        cost = k.m * vector(own(k), own(k)) + sum(C(k.m, z) * k.omega[z] * vector(*(k.steps(z, r) for r in RHO)) for z in k.alpha)
        ok = ok and cost <= 2.0 ** (-71.5 if n < 30 else -67.5)
        print("  %d of %d, %d | %.2g, %.2g | %.1f | %s | %.1f" % (t, n, h, min(mine), max(mine), max(bits[v] for v in mine), f"{k.counts()[3] + k.m:,}", log2(cost)))
    k, wide = KEYS[13, 19, 4], (7.2, 1.475)
    part = [[2.0 ** divergence(v) for v in [own(k)] + [k.steps(z, r) for z in k.alpha]] for r in wide]
    cost = sum(c * (1280 * a + 1536 * b + 2.0 ** -118.1) for c, a, b in zip([k.m] + [C(k.m, z) * k.omega[z] for z in k.alpha], *part))
    top = sum(c * abs(k.weights(13)[p]) * 2 ** BITS * 420 * 4 * most(k.steps(p[0], 7.2)) for p, c, _ in k.terms(13)[1])
    ok = ok and cost <= 2.0 ** -71.5 and max(k.budget(r) for r in wide) <= 1 and top < 2 ** 63
    print("  13 of 19, 4, on ML-DSA-65 at (7.2, 1.475): budget %.5f, price 2^%.1f, weighted sums under 2^%.1f" % (max(k.budget(r) for r in wide), log2(cost), log2(top)))
    spoilt = gt.divergence((own(KEYS[17, 25, 3]), 1, 2 ** 70))[0]
    ok = ok and spoilt > -60
    print("  control, a spoiled sampler: 2^%.1f" % spoilt)

    from _check_units import SMALL, UNITS, minutes, row
    print("6. T of N, h | shared seeds; hidden strings | store in kB | kB sent; received, at most | copies for one set; seeds hashed into their roots | copies for all sets;"
          " rests | core-minutes for all sets " + UNITS)
    for (t, n, h), k in KEYS.items():
        seeds, one, every, _, roots = k.counts()
        hashed = sum(c * C(n - min(z, h), h - min(z, h)) for (z, _), c, _ in k.terms(t)[1] if z > 1)
        print("  %d of %d, %d | %s; %d | %.1f | %.0f; %.0f | %s; %s | %s; %s | %.1f"
              % (t, n, h, f"{seeds:,}", C(k.m, h) + roots + 2 * k.m, (32 * (seeds + n) + 736 * 7) / 1e3, *(x / 1e3 for x in generation(n, h, 736 * 8 + 32, 736 * 7 * (n - t))),
                 f"{one:,}", f"{hashed:,}", f"{every:,}", f"{C(n - 1, t - 1):,}", minutes(every, C(n - 1, t - 1))))
    k = KEYS[23, 34, 4]
    print("  core-minutes for 1,000 listed sets: %s; all sizes from 17 to 25 on triples: %.0f; all sets of 21 of 25 on triples: %.1f; of 29 of 34 on fours: %.0f"
          % (", ".join("%.1f" % (1000 * x.t / x.n * minutes(x.counts()[1], 1)) for x in (KEYS[17, 25, 3], k, KEYS[23, 34, 5])), minutes(KEYS[17, 25, 3].counts()[2], sum(C(24, s - 1) for s in range(17, 26))),
             *(minutes(sum(C(x.n - 1, z - 1) * x.kappa[z] for z in range(1, x.n - s + 2)), C(x.n - 1, s - 1)) for x, s in ((KEYS[17, 25, 3], 21), (k, 29)))))
    old, other = (generation(25, g, 736 * 23 + 32, 0) for g in (9, 10))
    ok = ok and abs(old[0] / 21625.4e3 - 1) < 1e-4 and abs(old[1] / 21565.3e3 - 1) < 1e-4 and other[0] > 1.5 * old[0]
    print("  check, the same count on replicated pieces at 17 of 25: %.3f MB sent and %.3f received; control, with ten holders: %.1f MB sent" % (old[0] / 1e6, old[1] / 1e6, other[0] / 1e6))
    small, run = 60 * minutes(sum(C(18, s - 1) for s in range(13, 20)), C(18, 12)), row("cpu-party-keygen", "all", 25) / 1e3
    ok = ok and abs(small / run - 1) < 0.2 < abs(60 * minutes(sum(C(18, s - 1) for s in range(13, 20)), 0) / run - 1)
    print("  check of the units on a row that they do not read, replicated pieces at 13 of 19: %.0f s, where the run took %.0f; control, draws alone miss it" % (small, run))
    print("  at the %.2f ms a check of that row, all sets at 17 of 25 take %s core-minutes for h = 2 to 5"
          % (SMALL, ", ".join("%.0f" % minutes(KEYS[17, 25, h].counts()[2], C(24, 16), SMALL) for h in (2, 3, 4, 5))))
    print("  seconds for a new set at 17 of 25, h = 2 to 5: %s; core-hours for all sets of 23 of 34 on fours: %.0f, of them %.0f for the checks; GB for a table with a line for each set of up to nine that holds the party, at 4 and 8 bytes a value: %.0f, %.0f; for one polynomial: %.1f, %.1f, beside %.1f for the three exact sums of KeyCheck, 128 words of 8 bytes each, that each rest then keeps"
          % (", ".join("%.2f" % (60 * minutes(KEYS[17, 25, h].counts()[1], 1)) for h in (2, 3, 4, 5)), minutes(k.counts()[2], C(33, 22)) / 60, minutes(0, C(33, 22)) / 60,
             *(sum(C(24, z - 1) for z in range(1, 10)) * v * b / 1e9 for v in (sum(SIZES), 256) for b in (4, 8)), C(24, 16) * 3 * 128 * 8 / 1e9))
    print("all checks and controls hold" if ok else "FAILED")
