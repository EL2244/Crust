"""Sums of several open sessions against one-round signers whose commitments open whole ahead of the message.

Run: python3 open-sessions.py            prints each figure and asserts it
     python3 open-sessions.py --controls also changes one constant at a time and shows that an assertion then fails

The chance that k + 1 challenges meet a relation is counted exactly for k = 3, and by a saddle point otherwise. The
blocks of coordinates for each tree were found by a local search and are fixed here, so each figure is the estimated
cost of one algorithm, and a better one may exist.
"""
import random
import sys
from collections import defaultdict
from math import comb, e, erfc, expm1, factorial, lgamma, log, log2, pi, sqrt

import numpy as np

import rounds as toy

BASE = dict(tau44=39, tau65=49, tau87=60, level=192, omega=55, all_four=6, toy_sum=True, toy_first=26, toy_grind=True)


def ball(n, w):
    return (lgamma(n + 1) - lgamma(w + 1) - lgamma(n - w + 1)) / log(2) + w


def four_exact(n, tau, all_four):
    """The number of (c1, c2, c3, c*) of weight tau with c1 + c2 + c3 = c*. A coordinate is empty, holds two entries that
    cancel (2 patterns of signs), or holds all four (6 patterns)."""
    total = 0
    for d in range(tau + 1):
        for a in range(tau - d + 1):
            for b in range(tau - d - a + 1):
                parts, rest, ways = (d, a, a, b, b, tau - d - a - b, tau - d - a - b), n, 1
                for x in parts:
                    ways, rest = ways * comb(rest, x), rest - x
                    if rest < 0:
                        break
                else:
                    total += ways * all_four ** d * 2 ** (sum(parts) - d)
    return total


def group(x):
    """One coordinate on which vectors with tilts x sum to zero: log of the partition sum, means and covariance."""
    if len(x) == 1:
        return 0.0, np.zeros(1), np.zeros((1, 1))
    points = 2 * len(x) + 2
    c = 2 * np.cos(2 * pi * np.arange(points) / points)
    f = 1 + x[:, None] * c[None, :]
    f = np.where(np.abs(f) < 1e-12, 1e-12, f)
    size = np.log(np.abs(f)).sum(0)
    p = np.prod(np.sign(f), 0) * np.exp(size - size.max())
    r = x[:, None] * c[None, :] / f
    mean, second = (r * p).mean(1) / p.mean(), (r * p) @ r.T / points / p.mean()
    np.fill_diagonal(second, mean)
    return size.max() + log(p.mean()), mean, second - np.outer(mean, mean)


def chance(m, blocks, free, n, tau):
    """log2 of the chance that m uniform challenges meet all blocks. A block is a number of coordinates with groups of
    challenges, each of which sums to zero there. The other coordinates are free."""
    lx = np.full(m, log(0.12))
    for _ in range(80):
        x = np.exp(lx)
        pf = 2 * x / (1 + 2 * x)
        value, mean, cov = free * np.log(1 + 2 * x).sum(), free * pf, np.diag(free * pf * (1 - pf))
        for t, groups in blocks:
            seen = {}
            for g in groups if t else []:
                key = tuple(np.round(lx[g], 9))
                a, b, c = seen[key] = seen.get(key) or group(x[g])
                value += t * a
                mean[g] += t * b
                cov[np.ix_(g, g)] += t * c
        step = np.linalg.solve(cov, tau - mean)
        if np.abs(step).max() < 1e-9:
            break
        lx = lx + step * min(1, 0.7 / np.abs(step).max())
    value += -tau * lx.sum() - m / 2 * log(2 * pi) - np.linalg.slogdet(cov)[1] / 2 + (log(2) if free == 0 else 0)
    return value / log(2) - m * ball(n, tau)


def groups(m, level):
    return [list(range(i, min(i + 2 ** level, m))) for i in range(0, m, 2 ** level)]


def total(terms):
    return max(terms) + log2(sum(2 ** (x - max(terms)) for x in terms))


def tree(blocks, n, tau):
    """2^a lists of one size, the targets among them. Level j cancels block j. Returns log2 of the list size for one
    expected solution, and log2 of all list entries that are made."""
    a = len(blocks)
    sub = lambda j: chance(2 ** j, [(blocks[l], groups(2 ** j, l + 1)) for l in range(j)], sum(blocks[j:]), n, tau)
    s = -sub(a) / 2 ** a
    return s, total([s + a] + [2 ** j * s + sub(j) + a - j for j in range(1, a)])


def spine(blocks, n, tau, targets):
    """2^a - 1 short lists whose sums meet one long list of 2^targets targets in the last block."""
    a = len(blocks) - 1
    k = 2 ** a - 1
    full = [(blocks[l], groups(k, l + 1) + [[k]]) for l in range(a)] + [(blocks[a], [list(range(k + 1))])]
    s = (-chance(k + 1, full, 0, n, tau) - targets) / k
    terms = [min(2 ** j, k) * s + a - j + chance(min(2 ** j, k), [(blocks[l], groups(min(2 ** j, k), l + 1)) for l in range(j)],
                                                 sum(blocks[j:]), n, tau) for j in range(1, a + 1)]
    return s, total(terms)


def factor_bits(s, calls):
    """The largest log2 G at which 2^calls requests give some value of the factor 2^s times (a Poisson tail)."""
    r, low, high = 2 ** s, 0.0, 2.0 * calls
    for _ in range(80):
        g = (low + high) / 2
        mean = 2 ** (calls - g)
        tail = 0 if mean >= r else -(r * log2(r / (e * mean)) + mean * log2(e) + log2(2 * pi * r) / 2)
        low, high = (g, high) if g + tail >= 0 else (low, g)
    return low


def fixed_target(bits, tau, n=256):
    """Three sessions of one signer against a fixed c*, with a factor of the given bits: log2 of the work for four expected
    solutions, by exact counts. On a block of t coordinates outside the support of c*, c3 vanishes and c1 + c2 cancels."""
    def cost(t):
        rest, ways = n - tau - t, 0
        for d in range(tau + 1):
            for a in range(tau - d + 1):
                for b in range(min(tau - d - a, rest - a) + 1):
                    x = tau - d - a - b
                    ways += (factorial(tau) // (factorial(a) * factorial(b) * factorial(x) * factorial(d)) * 3 ** d
                             * comb(rest, a) * comb(rest - a, b) * comb(n - tau - a - b, x) * 2 ** (a + b + x))
        s = (2 - log2(ways) + 3 * ball(n, tau)) / 3
        pairs = log2(sum(comb(t, i) * 2 ** i * (comb(n - t, tau - i) * 2 ** (tau - i)) ** 2 for i in range(tau + 1))) - 2 * ball(n, tau)
        return total([log2(3) + s + bits, 2 * s + pairs])
    return min(cost(t) for t in range(100, 150, 4))


def lost(p, ratio):
    """Bits lost at the bound on z by a Gaussian sum of ratio times an honest variance, if an honest sum passes with chance p."""
    low, high = 1.0, 9.0
    for _ in range(60):
        t = (low + high) / 2
        low, high = (t, high) if (1 - erfc(t / sqrt(2))) ** 1280 < p else (low, t)
    return -1280 * log2(1 - erfc(t / sqrt(2 * ratio))) + log2(p)


PLAIN = {39: [(139, 117), (126, 54, 76), (117, 50, 34, 55), (109, 47, 32, 25, 43), (104, 44, 30, 24, 19, 35), (95, 41, 27, 21, 18, 15, 14, 25)],
         49: [(131, 125), (118, 56, 82), (108, 51, 37, 60), (100, 48, 34, 27, 47), (95, 45, 32, 25, 21, 38), (86, 41, 29, 23, 19, 16, 15, 27)],
         60: [(124, 132), (110, 58, 88), (100, 53, 39, 64), (92, 49, 36, 29, 50), (87, 45, 34, 27, 23, 40), (78, 41, 30, 24, 20, 18, 16, 29)]}
BOUND = {49: [(spine, (0, 0, 256)), (spine, (0, 0, 43, 213)), (spine, (0, 0, 28, 76, 152)), (spine, (0, 0, 0, 76, 64, 116)),
              (spine, (0, 0, 0, 40, 70, 55, 91)), (tree, (0, 0, 0, 0, 55, 59, 51, 91))],
         60: [(spine, (0, 0, 256)), (spine, (0, 0, 72, 184)), (spine, (0, 0, 58, 70, 128)), (spine, (0, 0, 24, 81, 58, 93)),
              (tree, (0, 0, 0, 75, 67, 114)), (tree, (0, 0, 0, 0, 63, 56, 49, 88))]}
SESSIONS = (3, 7, 15, 31, 63, 255)


def figures(c, show):
    def row(name, value, expected):
        show(f"{name}: {value}")
        assert value == expected, f"{name}: {value} is not {expected}"

    level = c["level"]
    show("Bits of the relation c1 + c2 + c3 = c*, exact and by the saddle point")
    for tau, want in ((c["tau44"], 276.6), (c["tau65"], 315.6), (c["tau87"], 351.9)):
        exact = 4 * ball(256, tau) - log2(four_exact(256, tau, c["all_four"]))
        row(f"  tau = {tau}", (round(exact, 1), round(float(-chance(4, [(256, [[0, 1, 2, 3]])], 0, 256, tau)), 1)), (want, want))
    def cancel(m, w1, w2, w3):  # triples of these weights on m coordinates that cancel in pairs
        a = (w1 + w2 - w3) // 2
        return comb(m, a) * comb(m - a, w1 - a) * comb(m - w1, w2 - a) * 2 ** (w1 + w2 - a)
    t = c["tau65"]
    row("Bits of the relation c1 + c2 = c* + 1 at tau = 49", round(3 * ball(256, t) - log2(3 * cancel(255, t - 1, t, t) + 3 * cancel(255, t - 1, t - 1, t - 1))), 276)
    row("Chance that two challenges cancel on one coordinate, ML-DSA-65", round((1 - c["tau65"] / 256) ** 2 + 2 * (c["tau65"] / 512) ** 2, 2), 0.67)
    show(f"No binding factor: log2 of the work for one expected solution, with 1, {', '.join(map(str, SESSIONS))} sessions")
    for name, tau, key, want in (("ML-DSA-44", c["tau44"], 39, [97, 85, 76, 70, 66, 63, 59]), ("ML-DSA-65", c["tau65"], 49, [114, 97, 86, 78, 73, 70, 65]),
                                 ("ML-DSA-87", c["tau87"], 60, [130, 108, 95, 86, 80, 76, 70])):
        row(f"  {name}", [round(1 + ball(256, tau) / 2)] + [round(tree(b, 256, tau)[1]) for b in PLAIN[key]], want)
    row("  three sessions at tau = 49: log2 of each list", round(float(tree(PLAIN[49][0], 256, c["tau65"])[0])), 94)
    show(f"With a binding factor and no free part: bits of G that the search beats within 2^{level} calls and steps, and the cap by counting")
    for name, tau, key, want, cap in (("ML-DSA-65", c["tau65"], 49, [157, 148, 152, 158, 164, 168, 173], [157, 148, 155, 164, 171, 177, 200]),
                                      ("ML-DSA-87", c["tau87"], 60, [125, 135, 144, 151, 158, 163, 172], [125, 136, 149, 161, 170, 176, 198])):
        beaten, caps = [round(2 * level - 2 - ball(256, tau))], [round(2 * level - 2 - ball(256, tau))]
        for k, (shape, b) in zip(SESSIONS, BOUND[key]):
            s, work = shape(b, 256, tau, level - 2) if shape is spine else shape(b, 256, tau)
            assert work <= level - (2 if shape is spine else 1), f"{name}, {k} sessions: the merges take 2^{work:.1f}"
            beaten.append(round(factor_bits(s, level - 1 - log2(k))))
            share = level - log2(k + 1)
            caps.append(round(factor_bits((-chance(k + 1, [(256, [list(range(k + 1))])], 0, 256, tau) - share) / k, share)))
        row(f"  {name}, beaten", beaten, want)
        row(f"  {name}, cap", caps, cap)
    two = -chance(3, [(256, [[0, 1, 2]])], 0, 256, c["tau87"])
    row("  ML-DSA-87, two sessions: bits of the relation, and bits of G beaten", (round(two), round(level - 2 - (two - level + 2) / 2)), (310, 130))
    row("  ML-DSA-87, requests with 12 zero bits: one session; two sessions by a plain join, and by counting alone",
        (round(1 + (ball(256, c["tau87"]) + 12) / 2, 1), round(float(1 + total([two / 2, two / 4 + 12])), 1), round(float(log2(3) + (two + 24) / 3), 1)), (135.5, 156.0, 112.9))
    row("  signs of a factor for 168 and for 200 bits", [next(x for x in range(99) if ball(256, x) >= b) for b in (168, 200)], [33, 42])
    row("  bits lost by 31 pieces for 17 at p = 0.99, and by a sum of three at p = 0.2 and 0.99",
        [round(lost(0.99, 31 / 17), 1), round(lost(0.2, 3)), round(lost(0.99, 3))], [1.7, 117, 18])
    row("  nine honest signers of 17 with 18 bits each: one search for five, three sessions for each other one",
        (round(2 + (5 * 18 + ball(256, c["tau65"])) / 2, 1), round(fixed_target(18, c["tau65"]), 1)), (159.7, 142.4))
    row("  bits of a dense ternary factor, and twice the level", (int(256 * log2(3)), 2 * level), (405, 384))
    show("Two jointly secret nonces with no free part, 31 signs: calls by counting alone plus bits lost at the bound on z, for 1, 3, 5, 7, 9, 15, 31 sessions")
    hidden = 69678  # the first nonce alone, since the forger picks the factor (variants/two_nonces_widths.out)
    costs = []
    for k in (1, 3, 5, 7, 9, 15, 31):
        relation = ball(256, c["tau65"]) if k == 1 else -chance(k + 1, [(256, [list(range(k + 1))])], 0, 256, c["tau65"])
        calls = log2(k + 1) + (relation + k * ball(256, 31)) / (k + 1)
        costs.append(round(calls - 1280 * log2(1 - erfc(524092 / sqrt(2 * k) / hidden))))
    row("  log2 of the cost", costs, [195, 204, 204, 208, 220, 291, 544])
    row("  two sessions with an offset, by counting alone", round(log2(3) + (276 + 2 * ball(256, 31)) / 3), 203)
    row("  one session with a free part of 2^20, 2^40 and 2^61 values",
        [round(total([ball(256, 31), 1 + (ball(256, c["tau65"]) + ball(256, 31) - f) / 2])) for f in (20, 40, 61)], [185, 175, 165])
    def beaten_free(f):  # the most bits of G that the forger with 2^f free values beats, in calls over chance
        b = ball(256, c["tau65"])
        def cost(g):
            use = -expm1(-2.0 ** min(f - g, 10))
            return min(log2((2 * sqrt(t / use * 2.0 ** (b - 2 * level)) + t / use * 2.0 ** (min(f, g + 10) - level)) / -expm1(-t)) + level
                       for t in (1.03 ** i for i in range(-300, 80)))
        return max(x / 10 for x in range(1400, 1930) if cost(x / 10) < level)
    row("  bits of G beaten with 2^0, 2^35, 2^37 and 2^45 free values, in calls over chance", [beaten_free(f) for f in (0, 35, 37, 45)], [155.3, 189.4, 190.4, 191.7])
    show("Three stock signatures, whose responses fill the box")
    row("  log2 of the chance that the sum of responses passes", round(1280 * log2(2 / 3)), -749)
    carry = total([log2(comb(1536, i)) + i * log2(1 / 3) + (1536 - i) * log2(2 / 3) for i in range(c["omega"] + 1)])
    row("  log2 of the chance that the hint can mend the carries of three low parts", round(carry), -615)


def toy_tree(c, show, runs):
    """Eight lists of random challenges on a ring of degree 48: the sizes that the saddle point predicts, and those found."""
    n, tau, size, blocks = 48, 5, 3000, (26, 9, 13)
    predicted = [2 ** (2 ** j * log2(size) + chance(2 ** j, [(blocks[l], groups(2 ** j, l + 1)) for l in range(j)], sum(blocks[j:]), n, tau))
                 for j in (1, 2, 3)]
    rng, found = np.random.default_rng(1), np.zeros(3)
    for _ in range(runs):
        lists = []
        for _ in range(8):
            v = np.zeros((size, n), np.int8)
            np.put_along_axis(v, rng.random((size, n)).argsort(1)[:, :tau], rng.choice((-1, 1), (size, tau)).astype(np.int8), 1)
            lists.append(v)
        start = 0
        for level, t in enumerate((c["toy_first"], 35 - c["toy_first"], 13)):
            merged = []
            for a, b in zip(lists[::2], lists[1::2]):
                index = defaultdict(list)
                for i, x in enumerate(-b[:, start:start + t]):
                    index[x.tobytes()].append(i)
                pairs = np.array([(i, j) for i, x in enumerate(a[:, start:start + t]) for j in index.get(x.tobytes(), ())]).reshape(-1, 2)
                merged.append(a[pairs[:, 0]] + b[pairs[:, 1]] if len(pairs) else a[:0])
            lists, start = merged, start + t
            found[level] += sum(map(len, lists)) / len(lists) / runs
    show(f"Toy tree: degree {n}, {tau} signs, 8 lists of {size}, {runs} runs; list sizes after each level, predicted and found")
    for p, f in zip(predicted, found):
        show(f"  {p:.1f}; {f:.1f}")
        assert abs(log2(f / p)) <= 0.3, f"the tree finds {f:.1f} where {p:.1f} is predicted"


def toy_forgery(rng, honest, classes, size, c):
    """Four signers with local nonces open their commitments whole ahead. Returns the number of solutions, and whether the
    sum of three sessions verifies."""
    box = lambda rows, width: [[rng.randint(-width, width) for _ in range(toy.N)] for _ in range(rows)]
    A = [[[rng.randrange(toy.Q) for _ in range(toy.N)] for _ in range(toy.L)] for _ in range(toy.K)]
    s1 = [box(toy.L, 1) for _ in range(4)]
    t = toy.add(toy.image(A, toy.add(*s1)), box(toy.K, toy.ETA))
    key = (A, [[(x % toy.Q + (1 << toy.D - 1) - 1) >> toy.D for x in p] for p in t])
    rho = [[0] * toy.N] if classes == 1 else [[int(i == j) for i in range(toy.N)] for j in range(classes)]
    yd, ye = ([[box(toy.L, w) for _ in range(4)] for _ in range(3)] for w in (5 * 2 ** 15, toy.ETA))
    wd, we = ([[toy.add(toy.image(A, y), box(toy.K, w)) for y in ys] for ys in yy] for yy, w in ((yd, 2 ** 12), (ye, toy.ETA)))
    mixed = lambda i, r, parties: toy.add(*[toy.add(wd[i][j], toy.scale(rho[r], we[i][j])) for j in parties])
    lists = []
    for i in range(3):  # the forger keeps the requests whose factor is the first one
        w1 = toy.high(mixed(i, 0, range(4)))
        lists.append([toy.point(rng.randbytes(64), w1)[1] for _ in range(size) if rng.randrange(classes) == 0])
    target = toy.high(toy.add(*[mixed(i, 0, range(honest)) for i in range(3)]))
    sums = defaultdict(list)
    for x in lists[0]:
        for y in lists[1]:
            sums[tuple(a + b for a, b in zip(x, y))].append((x, y))
    messages = [rng.randbytes(64) for _ in range(size)]
    found = [(pair, x, mu, ch) for mu in messages for ch in [toy.point(mu, target)[1]] for x in lists[2]
             for pair in sums.get(tuple(a - b for a, b in zip(ch, x)), ())]
    if not found:
        return 0, False
    (c1, c2), c3, mu, ch = found[0]
    answers = [toy.add(yd[i][j], toy.scale(rho[0], ye[i][j]), toy.scale(ci, s1[j]))
               for i, ci in enumerate((c1, c2, c3 if c["toy_sum"] else c1)) for j in range(honest)]
    z = toy.add(*answers, *[toy.scale(ch, s1[j]) for j in range(honest, 4)])
    return len(found), toy.verify(key, mu, toy.finish(key, mu, target, z))


def toy_sums(c, show, runs):
    rate = four_exact(toy.N, toy.TAU, 6) / toy.TOY_B ** 4
    size = round(rate ** -0.25)
    show(f"Toy forgery: degree {toy.N}, {toy.TAU} signs, four signers, three sessions, 4 lists of {size}, {runs} runs a row")
    show(f"  one session with the same calls matches with chance {1 - (1 - 2 * size / toy.TOY_B) ** (2 * size):.2f}")
    show("  scheme; solutions per run; expected; forged")
    for name, honest, classes, low, high in (("one honest signer", 1, 1, 0.45, 0.7), ("two honest signers, six pieces", 2, 1, 0.05, 0.25),
                                             ("one honest signer, a factor among 16", 1, 16, 0, 0.02)):
        rng = random.Random(name)
        results = [toy_forgery(rng, honest, classes, size, c) for _ in range(runs)]
        mean, won = (sum(x[i] for x in results) / runs for i in (0, 1))
        show(f"  {name}; {mean:.2f}; {size ** 4 * rate / classes ** 3:.2f}; {won:.2f}")
        assert low <= won <= high and abs(mean - size ** 4 * rate / classes ** 3) <= 5 / sqrt(runs), f"toy, {name}: {mean:.2f}, {won:.2f}"


def toy_salt(c, show, runs):
    """One session and a factor among 16. The request holds a salt that enters the factor and not the challenge."""
    m, won, calls = toy.sizes(1, 1)[0], 0, 0
    rng = random.Random("salt")
    for _ in range(runs):
        group = toy.Group(rng, 16, False)
        cells = {toy.point(mu, group.w1[0])[1]: mu for mu in (rng.randbytes(64) for _ in range(m))}
        match = next(((cells[ch], mu, ct) for mu in (rng.randbytes(64) for _ in range(m)) for ct, ch in [toy.point(mu, group.w1[0])] if ch in cells), None)
        calls += 2 * m
        if match:
            plain = group.binder
            tries = next(s for s in range(999) if plain(match[0] + s.to_bytes(2, "big")) == 0) if c["toy_grind"] else 0
            calls += tries + 1
            group.binder = lambda mu: plain(mu + tries.to_bytes(2, "big"))
            won += toy.verify(group.key, match[1], (match[2], *group.sign(match[0])[1:]))
    show(f"Toy with a free salt: a factor among 16, {calls / runs:.0f} calls a run, forged {won / runs:.2f}; with no free part the same rate takes {sum(toy.sizes(16, 2)) + toy.sizes(16, 2)[0]} calls")
    assert won / runs >= 0.45, f"toy with a salt: {won / runs:.2f}"


def main():
    figures(BASE, print)
    toy_tree(BASE, print, 40)
    toy_sums(BASE, print, 300)
    toy_salt(BASE, print, 300)
    if "--controls" in sys.argv:
        print("Controls")
        for name, value in dict(tau44=41, tau65=47, tau87=58, level=190, omega=80, all_four=2, toy_sum=False, toy_first=23, toy_grind=False).items():
            test = {"toy_sum": lambda c: toy_sums(c, lambda s: None, 100), "toy_grind": lambda c: toy_salt(c, lambda s: None, 100), "toy_first": lambda c: toy_tree(c, lambda s: None, 20)}
            try:
                test.get(name, lambda c: figures(c, lambda s: None))({**BASE, name: value})
            except AssertionError as error:
                print(f"  {name} = {value}: fails, as it must ({error})")
            else:
                sys.exit(f"  {name} = {value}: the control did not fail")


if __name__ == "__main__":
    main()
