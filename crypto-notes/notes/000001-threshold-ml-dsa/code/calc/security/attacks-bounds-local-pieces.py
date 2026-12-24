"""What the makers of local nonce pieces read on passes (proofs/lower-bounds/local-nonce-sharing.md, section 4; reject.md, section 6).

Run: python3 attacks-bounds-local-pieces.py   (about six minutes on four cores)

All parties follow the protocol. A reader holds its own piece of each nonce, and sees the challenge and the response of each pass.
1. Full size. The nonce is a wide box plus narrow boxes of half-width 40, under all tests of FIPS 204. The wide box passes gamma1 by 40 beside one
   box, which covers the test at each shift, and by 300 beside 24, which covers it at all but 2 places in 100,000. The maker of the wide box takes its piece off
   z and reads s1 by the mean of c* x, by least squares, and by a fit in a high norm, which uses the edges of one narrow box. s1 signs.
   Control: an onlooker, who has z alone.
2. The standard's test on z at narrower ranges, on one polynomial: the slopes and the errors of three readers, the rule
   deviation / (slope sqrt(49 passes)) for the error, a rounding that finds the polynomial, and the counts at full range by this rule.
3. A joint Gaussian test that splits the key afresh in each attempt, with mean s / T. One party reads its own piece alone.
   Controls: an onlooker, who reads z on the same passes, and a split that gives this party the mean 0.
4. One fixed split for each signer set, drawn anew for each set. A party finds its part on passes. With the parts given, their mean over sets gives s1.
   Controls: committees with too few sets, and too few sets read.
5. T - 1 signers read the honest response. Least squares finds what the test does not cancel. Control: the test cancels the whole shift.

Ideal: the sharing of the key and the joint tests are a box. From part 2 on a seeded generator stands for the hash, and widths are narrower.
Where a line says "by places", the nonce is uniform on a range that covers each shift, so passes are drawn place by place with the same law.
Counts by the rule are for a chance of 1/2 that all coefficients round right. A union bound at 1/2 gives up to 0.1 bit more.
"""
from math import comb, log, log2, sqrt
from multiprocessing import Pool

from scipy.special import erfcinv

from _bounds_plays import *

HALF = 40
margin = lambda n: sqrt(2) * erfcinv(1 - 0.5 ** (1 / n))  # n coefficients all round right with chance 1/2 at an error of 1 / (2 margin)
count_for = lambda deviation, n: (2 * margin(n) * deviation) ** 2 / TAU


# Part 1.
def high_norm(c, x, start):
    """Newton steps on the sum of |x - c s|^p for rising p, on one polynomial."""
    at = (np.arange(N)[:, None] - np.arange(N)[None, :])
    C = (c[:, at % N] * np.where(at >= 0, 1, -1)).reshape(-1, N).astype(np.float32)
    s, x = start.copy(), x.reshape(-1).astype(float)
    for p in (4, 8, 16, 32, 64):
        for _ in range(3):
            r = x - C @ s
            weight = (np.abs(r) / np.abs(r).max()) ** (p - 2)
            keep = weight > 1e-4
            rows, weight = C[keep], weight[keep].astype(np.float32)
            s += np.linalg.solve((rows.T @ (rows * weight[:, None])).astype(float), rows.T @ (weight * r[keep])) / (p - 1)
    return s


def wide_and_narrow(job):
    """Right polynomials at each stop for three readers and the onlooker, and whether s1 from least squares signs at the last stop."""
    seed, boxes, stops = job
    extra = HALF if boxes == 1 else 300
    rng = np.random.default_rng(seed)
    key, maker, onlooker, seen, rows, sent, accepted = Key(rng), Sums(L), Sums(L), [], [], 0, []
    for stop in stops:
        while maker.count < stop:
            wide = rng.integers(-GAMMA1 - extra, GAMMA1 + extra + 1, (128, L, N))
            y = wide + rng.integers(-HALF, HALF + 1, (boxes, 128, L, N), dtype=np.int8).sum(0, dtype=np.int64)
            messages = [b"message %d" % (sent + i) for i in range(128)]
            sent += 128
            at, ct, c, z, h = (x[:stop - maker.count] for x in stock_tests(key, messages, y))
            if len(accepted) < 20:
                accepted += [verify(key.pk, messages[i], sig_encode(*x)) for i, x in zip(at, zip(ct, z, h))]
            maker.add(c, z - wide[at])
            onlooker.add(c, z)
            seen.append((c, z - wide[at]))
        right = lambda e: int((np.rint(e) == key.s1).all(1).sum())
        fit = 0
        if boxes == 1 and stop <= 56:
            c, x = (np.concatenate(v) for v in zip(*seen))
            fit = right(np.array([high_norm(c, x[:, r], maker.least_squares()[r]) for r in range(L)]))
        rows.append((right(maker.mean()), right(maker.least_squares()), fit, right(onlooker.least_squares())))
    return rows, all(accepted), forges(key.pk, np.rint(maker.least_squares()).astype(np.int64), rng), forges(
        key.pk, np.rint(onlooker.least_squares()).astype(np.int64), rng)


def crossing(stops, shares):
    """The first count at which half of the polynomials are right, between two stops in logarithms."""
    for (a, x), (b, y) in zip(zip(stops, shares), zip(stops[1:], shares[1:])):
        if x < 0.5 <= y:
            return log2(a) + (0.5 - x) / (y - x) * log2(b / a)


def part_one(pool):
    print("1. Full size. Narrow boxes; keys; log2 of the passes at which half of the polynomials are right: mean, least squares, high norm; by the rule")
    for boxes, seeds, stops in ((1, 8, [28, 36, 44, 56, 224, 320, 448, 640, 896, 1280]), (24, 4, [5000, 7000, 8500, 10000, 12000, 14500, 22000])):
        got = pool.map(wide_and_narrow, [(100 * boxes + s, boxes, stops) for s in range(seeds)])
        shares = np.array([g[0] for g in got]).sum(0) / (L * seeds)
        at = [crossing(stops, shares[:, i]) for i in range(3)]
        noise = boxes * HALF * (HALF + 1) / 3
        rule = [log2(count_for(sqrt(noise + v), N)) for v in (48 * 20 / 3, 0)]
        check(f"{boxes}; {seeds}; {at[0]:.1f}, {at[1]:.1f}, " + (f"{at[2]:.1f}" if at[2] else "-") + f"; {rule[0]:.1f}, {rule[1]:.1f}",
              abs(at[0] - rule[0]) < 0.3 and abs(at[1] - rule[1]) < 0.3 and (boxes > 1 or at[2] is not None and at[2] < 6))
        check(f"   the stock verifier accepts the sampled passes, and s1 after {stops[-1]} passes signs: {sum(g[2] for g in got)} of {seeds}",
              all(g[1] and g[2] for g in got))
        check(f"   control, the onlooker: right polynomials {int(shares[:, 3].max() * L * seeds)}, forgeries {sum(g[3] for g in got)}",
              shares[:, 3].max() == 0 and not any(g[3] for g in got))


# Part 2.
def pieces(form, gamma, rng, shape):
    """The nonce, and the piece of the reader. The onlooker of two boxes has none."""
    if form == "two boxes":
        return rng.integers(-gamma // 2 + 1, gamma // 2 + 1, shape) + rng.integers(-gamma // 2, gamma // 2, shape), None
    if form == "wide box":
        wide = rng.integers(-gamma - HALF, gamma + HALF + 1, shape)
        return wide + rng.integers(-HALF, HALF + 1, shape), wide
    y = rng.integers(-gamma, gamma, shape)
    weight = gamma >> (int(form[-1]) - 1)  # digit j from the top of y + gamma, centred
    return y, weight * ((y + gamma) // weight % 2 - 0.5)


def public_slope(form, gamma):
    """Slope and deviation on a pass, from the public law of the pieces."""
    bound = gamma - BETA
    if form == "two boxes":
        v = np.arange(-gamma + 1, gamma, dtype=float)
        mass = gamma - np.abs(v)
        mean = lambda d: ((v + d) * mass)[np.abs(v + d) < bound].sum() / mass[np.abs(v + d) < bound].sum()
        return (mean(18) - mean(-18)) / 36, sqrt((v * v * mass)[np.abs(v) < bound].sum() / mass[np.abs(v) < bound].sum())
    if form == "wide box":
        return 1, sqrt(bound**2 / 3 + HALF * (HALF + 1) / 3)
    j = int(form[-1])
    return gamma / 2**j / (bound - 0.5), gamma / 2**j


def box_test(job):
    form, gamma, passes, by_places, seed, key_seed = job
    rng, s, sums, tried = np.random.default_rng(seed), np.random.default_rng(key_seed).integers(-ETA, ETA + 1, (1, N)), Sums(1), 0
    while sums.count < passes:
        c = challenges(rng, 4096)
        shift = times(c, s)
        y, own = pieces(form, gamma, rng, shift.shape)
        while by_places and (out := np.abs(y + shift) >= gamma - BETA).any():
            y[out], own[out] = pieces(form, gamma, rng, out.sum())
        good = np.abs(y + shift).max((1, 2)) < gamma - BETA
        sums.add(c[good], (y + shift)[good] if own is None else -own[good])
        tried += len(c)
    return sums, tried, s


def joined(got):
    total = got[0][0]
    for g in got[1:]:
        total.top, total.bottom, total.count = total.top + g[0].top, total.bottom + g[0].bottom, total.count + g[0].count
    return total, sum(g[1] for g in got), got[0][2]


def part_two(pool):
    print("2. The test on z at the range gamma. Form; gamma; passes; pass rate; slope found, and from the law; error found over error by the rule")
    forms = ("two boxes", "wide box", "digit 1", "digit 2", "digit 3")
    for form in forms:
        for gamma, passes in ((2**14, 100000), (2**15, 240000)):
            sums, tried, s = joined(pool.map(box_test, [(form, gamma, passes // 4, False, (gamma, i), 5) for i in range(4)]))
            (slope, deviation), (a, error) = public_slope(form, gamma), share(sums.mean(), s)
            rule = deviation / sqrt(TAU * sums.count)
            spread = rule / sqrt((s * s).sum())
            check(f"{form}; 2^{log2(gamma):.0f}; {sums.count}; {sums.count / tried:.3f}; {a:.2f} +- {spread:.2f}, {slope:.3f}; {error / rule:.2f}",
                  abs(a - slope) < 3.5 * spread and abs(error / rule - 1) < 0.15)
    print("   Rounding. Form; gamma; passes, which are 1.6 and 0.1 times the count by the rule; right coefficients of 256")
    for form, gamma, by_places in (("two boxes", 2**12, False), ("wide box", 2**10, True), ("digit 1", 2**10, True), ("digit 2", 2**10, True)):
        slope, deviation = public_slope(form, gamma)
        need, right = count_for(deviation / slope, N), []
        for factor in (1.6, 0.1):
            sums, _, s = joined(pool.map(box_test, [(form, gamma, int(factor * need / 4), by_places, (gamma, 9, i), 6) for i in range(4)]))
            right.append((sums.count, int((np.rint(sums.mean() / slope) == s).sum())))
        check(f"{form}{', by places' if by_places else ''}; 2^{log2(gamma):.0f}; {right[0][0]}: {right[0][1]}; control, {right[1][0]}: {right[1][1]}",
              right[0][1] == N and right[1][1] < 220)
    full = [log2(count_for(d / k, N)) for k, d in (public_slope(f, GAMMA1) for f in forms)]
    check("scaled to 2^19, log2 of the passes for one polynomial: " + ", ".join(f"{f} {x:.1f}" for f, x in zip(forms, full)),
          [round(x, 1) for x in full] == [35.0, 36.0, 37.6, 37.6, 37.6])


# Parts 3 to 5.
def joint_test(job):
    """T Gaussian pieces of deviation width. The test removes the shift c r_i from piece i, by one coin on the sum of the scores.
    Gives the sums of party 0 on its own piece and of an onlooker on z, as two rows."""
    form, T, width, eta, noise, passes, seed = job
    fixed = np.random.default_rng(7)
    s = fixed.integers(-eta, eta + 1, N).astype(float)
    mean = np.full(T, 1 / T) if form != "mean 0" else np.r_[0, np.full(T - 1, 1 / (T - 1))]
    split = lambda g, n: mean[:, None] * s + (e := g.normal(0, noise, (n, T, N))) - e.mean(1, keepdims=True)
    kept = split(fixed, 1)
    longest = 1.35 * sqrt(TAU * ((kept**2).sum() + T * N * noise**2 * (form != "fixed"))) / width
    level = longest * sqrt(40 * log(2)) + longest**2 / 2
    rng, own, tried = np.random.default_rng(seed), Sums(2), 0
    while own.count < passes:
        c = challenges(rng, 2048)
        v = coefficients(values(c)[:, None] * values(kept if form == "fixed" else split(rng, 2048))) / width
        y = np.rint(rng.normal(0, width, v.shape))
        length = (v * v).sum((1, 2))
        good = (length <= longest**2) & (np.log(rng.random(2048)) < -length / 2 - (y * v).sum((1, 2)) / width - level)
        own.add(c[good], np.stack([-y[good, 0], np.rint((y[good] + width * v[good]).sum(1))], axis=1))
        tried += len(c)
    return own, tried, (kept[0, :1] if form == "fixed" else s[None])


def part_three(pool):
    print("3. A fresh split in each attempt. T; width of a piece; passes; pass rate; share of s in T times the estimate; error found over error by the rule; share of s in z")
    for form, T, width, passes in (("fresh", 3, 1200, 40000), ("fresh", 3, 2400, 120000), ("fresh", 5, 1200, 60000), ("mean 0", 3, 1200, 40000)):
        sums, tried, s = joined(pool.map(joint_test, [(form, T, width, ETA, 1.5, passes // 4, (T, width, i)) for i in range(4)]))
        (a, error), seen = share(T * sums.least_squares()[:1], s), share(sums.least_squares()[1:], s)[0]
        rule = T * width / sqrt(TAU * sums.count)
        spread = rule / sqrt((s * s).sum())
        check(f"{'control, mean 0; ' * (form == 'mean 0')}{T}; {width}; {sums.count}; {sums.count / tried:.3f}; {a:.2f} +- {spread:.2f}; {error / rule:.2f};"
              f" {seen:.2f} +- {spread / sqrt(T):.2f}", abs(a - (form == "fresh")) < 3.5 * spread and abs(error / rule - 1) < 0.15 and abs(seen) < 3.5 * spread / sqrt(T))
    right = []
    for form in ("fresh", "mean 0"):
        sums, tried, s = joined(pool.map(joint_test, [(form, 2, 200, 1, 0.3, 45000, (2, 200, i)) for i in range(4)]))
        right.append(int((np.rint(2 * sums.least_squares()[:1]) == s).sum()))
    check(f"rounding, T = 2, a ternary polynomial, width 200, {sums.count} passes: {right[0]} of 256 right; control, mean 0: {right[1]}",
          right[0] == N and right[1] < 128)
    whole, cheap = log2(count_for(24500, K * N)), log2(4 / 3 * 124000 * 24500 / (TAU * 1.35 * 6.83))
    check(f"scaled: pieces of width sigma / sqrt(T) give the error of an open nonce after T times the passes, so s2 rounds after T 2^{whole:.1f} at"
          f" 24,500 (proved for an open nonce: 2^29.7), and the point (1.35, 6.83) of the curve in leak.py, with its factor 4/3 for a chance of 1/4,"
          f" is met after T 2^{cheap:.1f}", round(whole, 1) == 29.2 and round(cheap, 1) == 23.1)


def parts_of_sets(job):
    """The sum of party 0's parts of s1 over sets. A part is s1 / T plus a noise, and the noises of a set sum to zero."""
    s1, T, noise, sets, seed = job
    rng, total = np.random.default_rng(seed), np.zeros(s1.shape)
    for _ in range(sets // 64):
        e = rng.standard_normal((64, 2, *s1.shape), dtype=np.float32) * noise
        total += (s1 / T + e[:, 0] * (1 - 1 / T) - e[:, 1] * sqrt(T - 1) / T).sum(0)  # e[:, 1] sqrt(T - 1) is the sum of the other noises
    return total


def part_four(pool):
    print("4. A fixed split for each set")
    sums, tried, part = joined(pool.map(joint_test, [("fixed", 3, 1200, ETA, 1.5, 10000, (4, i)) for i in range(4)]))
    a, error = share(sums.least_squares()[:1], part)
    rule = 1200 / sqrt(TAU * sums.count)
    check(f"a party finds its part on passes: T = 3, width 1200, {sums.count} passes, share {a:.2f} +- {rule / sqrt((part**2).sum()):.2f},"
          f" error over rule {error / rule:.2f}", abs(a - 1) < 0.1 and abs(error / rule - 1) < 0.15)
    print("   Parts given. T of N; noise; sets that hold the party; sets read; right coefficients of 1,280; forgery")
    for T, n, noise, read in ((3, 5, 2.6, None), (7, 10, 2.6, None), (9, 25, 2.6, 51200), (17, 25, 2.6, 153600), (17, 25, 2.6, 15360)):
        rng = np.random.default_rng(T)
        key, sets = Key(rng), comb(n - 1, T - 1)
        if read:
            estimate = T * sum(pool.map(parts_of_sets, [(key.s1, T, noise, read // 4, (T, i)) for i in range(4)])) / read
        else:
            e = rng.normal(0, noise, (sets, T, L, N))
            estimate = T * (key.s1 / T + e[:, 0] - e.mean(1)).mean(0)
        guess = np.rint(estimate).astype(np.int64)
        right, forged = int((guess == key.s1).sum()), forges(key.pk, guess, rng)
        need = (2 * margin(L * N) * noise * sqrt(T * (T - 1))) ** 2
        check(f"{'control, ' * bool((read or sets) < need)}{T} of {n}; {noise}; {sets}; {read or sets}, where the rule asks {need:.0f}; {right}; {forged}", forged == ((read or sets) > need))


def partial_test(job):
    """One honest piece. The test removes the shift c e, for e = theta u, by Gaussian rejection. The others read z = y + c u."""
    theta, width, eta, passes, seed = job
    u = np.random.default_rng(8).integers(-eta, eta + 1, (1, N))
    longest = 1.35 * theta * sqrt(TAU * (u * u).sum()) / width
    level = longest * sqrt(40 * log(2)) + longest**2 / 2
    rng, sums, tried = np.random.default_rng(seed), Sums(1), 0
    while sums.count < passes:
        c = challenges(rng, 4096)
        shift = times(c, u)
        y, v = np.rint(rng.normal(0, width, shift.shape)), theta * shift / width
        length = (v * v).sum((1, 2))
        good = (length <= longest**2) & (np.log(rng.random(4096)) < -length / 2 - (y * v).sum((1, 2)) / width - level)
        sums.add(c[good], (y + shift)[good])
        tried += len(c)
    return sums, tried, u


def part_five(pool):
    print("5. A test that cancels a share theta of the shift. theta; width; passes; pass rate; share of the key part in the estimate; error over rule;"
          " squared length of the cancelled shift, under 1/p - 1")
    for theta, width, passes in ((0, 1500, 20000), (0.5, 1500, 20000), (0.5, 3000, 80000), (0.9, 1500, 60000), (1, 1500, 60000)):
        sums, tried, u = joined(pool.map(partial_test, [(theta, width, ETA, passes // 4, (width, i)) for i in range(4)]))
        a, error = share(sums.least_squares(), u)
        rule, moved = width / sqrt(TAU * sums.count), theta**2 * TAU * (u * u).sum() / width**2
        spread = rule / sqrt((u * u).sum())
        check(f"{'control, ' * (theta == 1)}{theta}; {width}; {sums.count}; {sums.count / tried:.3f}; {a:.2f} +- {spread:.2f}; {error / rule:.2f};"
              f" {moved:.3f}, {tried / sums.count - 1:.2f}", abs(a - 1 + theta) < 3.5 * spread and abs(error / rule - 1) < 0.15 and moved <= tried / sums.count - 1)
    right = []
    for theta in (0.5, 1):
        sums, tried, u = joined(pool.map(partial_test, [(theta, 250, 1, 75000, (250, i)) for i in range(4)]))
        right.append(int((np.rint(2 * sums.least_squares()) == u).sum()))
    check(f"rounding, a ternary part, width 250, {sums.count} passes: {right[0]} of 256 right at theta = 1/2; control, theta = 1: {right[1]}",
          right[0] == N and right[1] < 128)


if __name__ == "__main__":
    with Pool(4) as pool:
        for part in (part_one, part_two, part_three, part_four, part_five):
            part(pool)
    done()
