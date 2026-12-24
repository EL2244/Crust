"""The rows of proofs/glaze-helpers-whole.md: keys on one level of seeds, their rests, and the numbers of signing."""
from _shared_keys import FILTER, RHO, SCALE, Fraction, comb, combinations, fft, kappa, lcm, log, np, statistic, steps

# kind, T, N, f, active, deviations of the summed nonces, B in 10^-4, level in 10^-2, chain, forms (o online, a ahead, d dealt), bits of a cell
ROWS = (("ramp", 5, 5, 2, 3, 115000, 20250, 658, 107, 12, "oa", 10), ("triangle", 5, 5, 2, 3, 115000, 20000, 597, 97, 12, "oa", 10),
        ("stock", 5, 5, 2, 3, 100000, 21250, 822, 134, 13, "oa", 10), ("ramp", 7, 7, 3, 4, 117500, 20500, 803, 152, 13, "oa", 10),
        ("triangle", 7, 7, 3, 4, 115000, 20500, 682, 129, 13, "oa", 10), ("stock", 7, 7, 3, 4, 105000, 21750, 935, 177, 14, "oa", 10),
        ("ramp", 9, 9, 4, 5, 120000, 21500, 908, 192, 15, "oa", 10), ("ramp", 9, 9, 4, 7, 115000, 20500, 564, 141, 13, "o", 10),
        ("ramp", 9, 9, 4, 9, 115000, 20500, 425, 120, 13, "o", 10), ("triangle", 9, 9, 4, 5, 117500, 20750, 756, 160, 14, "oa", 10),
        ("stock", 9, 9, 4, 5, 107500, 22250, 1027, 217, 15, "oa", 10), ("ramp", 11, 11, 5, 6, 122500, 21750, 1024, 238, 16, "a", 10),
        ("ramp", 11, 11, 5, 9, 115000, 20750, 546, 155, 14, "o", 10), ("triangle", 11, 11, 5, 6, 117500, 21000, 826, 192, 15, "oa", 10),
        ("ramp", 9, 13, 4, 5, 120000, 21500, 966, 205, 15, "a", 10), ("ramp", 13, 13, 6, 7, 123500, 22350, 1120, 281, 17, "a", 10),
        ("ramp", 13, 13, 6, 13, 115000, 20750, 441, 151, 13, "o", 10), ("triangle", 13, 13, 6, 7, 120000, 21750, 868, 218, 15, "oa", 10),
        ("stock", 13, 13, 6, 7, 112500, 23250, 1177, 295, 17, "oa", 10), ("ramp", 17, 17, 8, 9, 127500, 23250, 1296, 369, 19, "a", 10),
        ("ramp", 17, 17, 8, 17, 114000, 21250, 451, 177, 14, "o", 10), ("triangle", 17, 17, 8, 9, 122500, 22250, 973, 278, 17, "a", 10),
        ("stock", 17, 17, 8, 9, 115000, 24250, 1294, 368, 19, "a", 10), ("teams", 9, 25, 4, 6, 115000, 20350, 539, 125, 13, "o", 10),
        ("teams", 13, 19, 6, 9, 115000, 20750, 543, 155, 14, "o", 10), ("teams", 17, 25, 8, 12, 117500, 21000, 547, 180, 14, "o", 10),
        ("ramp", 25, 25, 12, 25, 115000, 22250, 463, 222, 15, "d", 10), ("ramp", 25, 25, 12, 25, 120000, 21250, 430, 206, 15, "d", 11))
# (N, active): variance of a piece, for each size of group the variance of a noise and the weights in 2^-20, variance of a centre noise
RAMP = {(5, 3): ("3.648", {2: ("4.134", (356553, 133444))}, None),
        (7, 4): ("3.357", {2: ("8.547", (217641, 64269))}, None),
        (9, 5): ("4.628", {2: ("27.31", (77583, 28739)), 3: ("23.95", (72595, 11905, 16898))}, None),
        (9, 7): ("0.3846", {2: ("1.217", (297691, 145132))}, None),
        (11, 6): ("5.974", {2: ("32", (75852, 25292)), 4: ("41.25", (42491, 3363, 3084, 3735))}, None),
        (11, 9): ("0.2161", {2: ("0.7807", (298289, 147796))}, None),
        (13, 5): ("11.2", {3: ("145.2", (17257, 4530, 3713)), 7: ("108.5", (15443, 970, 337, 254, 802, 0, 0))}, None),
        (13, 7): ("7.088", {2: ("62.88", (42580, 14738)), 3: ("147.6", (14774, 2805, 2913)), 5: ("72.98", (24121, 1038, 644, 757, 1256))}, None),
        (17, 9): ("11.37", {3: ("137.1", (18125, 4287, 5192)), 7: ("120.8", (14408, 584, -44, -5, 275, -47, -977))}, "100"),
        (9, 9): ("1/5", {}, None), (13, 13): ("1/7", {}, None), (17, 17): ("1/9", {}, None), (25, 25): ("1/13", {}, None)}
TEAMS = {(25, 6): (4, 4, 4, 4, 4, 5), (19, 9): (2,) * 8 + (3,), (25, 12): (2,) * 11 + (3,)}
STOCK = Fraction(20, 3)
name = lambda r: f"{r[0]} {r[3] + 1} of {r[2]}, {r[4]} active" + (", 11 bits" if r[11] == 11 else "")
margin_of = lambda r, b: log(2) / 256 + ((0.0247 * b + 2.1e-5) if "d" in r[10] else (0.0236 * b + 1e-5))


def widths(row):
    """The two variances that the key check reads, omega^2, and the integer bound on kappa."""
    v = row[5]**2 // row[4], row[6]**2 // row[4] - -(-4**(23 - row[11]) // 12)
    return v, max(1200**2 / v[1], 32 * 1183**2 / v[0]), int(row[7] * SCALE / 10**4)


def energy(rests, row):
    v, omega, _ = widths(row)
    return (abs(fft(rests)[..., :128])**2 / np.repeat(v, [5, 6])[:, None].astype(rests.dtype)).sum(axis=1) / (1 - omega)


def key(row):
    """(variance of a piece, estimates, centre noise, pieces, hidden pieces, most holders of a piece, L, rests that the check reads)."""
    kind, _, n, f, a = row[:5]
    if kind == "ramp":
        g = n - a + 1
        return *RAMP[n, a], comb(n, a - 1), comb(n - f, g), g, lcm(*range(1, min(g, a) + 1)), n * comb(n - 1, a - 1)
    if kind == "teams":
        return Fraction(1, a - f), {}, None, a, a - f, max(TEAMS[n, a]), 1, a
    return (1 if kind == "triangle" else None), {}, None, f + 2, 1, 2, 2, f + 5


def level(row, a=4):
    """The size g of the seeded groups. With dealt masks, a receivers share a key with a dealer."""
    return max(key(row)[5], a + 1, 2) if "d" in row[10] else max(key(row)[5], row[1] - row[3])


def left(n, a, ramp=None):
    """For a piece with k holders in the active set: the weight that a rest keeps on it."""
    g, sizes = n - a + 1, (ramp or RAMP[n, a])[1]
    return {k: Fraction(1, k) - Fraction(sum(b * comb(k - 1, i) * comb(g - k, s - 1 - i) for s, (_, beta) in sizes.items() for i, b in enumerate(beta)), 2**20)
            for k in range(1, min(g, a) + 1)}


def rest_variance(row):
    """The variance of a coefficient of the longest rest in each part, in squared steps of 2^-10."""
    kind, _, n, f, a = row[:5]
    if kind == "stock":
        return [Fraction(5, 4) * STOCK * 2**20] * 2
    if kind != "ramp":
        return [x * (Fraction(5, 4) if kind == "triangle" else 1) for x in steps(key(row)[0])]
    g, (v, sizes, _) = n - a + 1, RAMP[n, a]
    pieces = sum(comb(a - 1, k - 1) * comb(g - 1, g - k) * x * x for k, x in left(n, a).items())
    noise = lambda p: sum(steps(w)[p] * comb(a - 1, i) * comb(g - 1, s - 1 - i) * Fraction(b, 2**20)**2 for s, (w, beta) in sizes.items() for i, b in enumerate(beta))
    return [pieces * steps(v)[p] + noise(p) for p in (0, 1)]


def kept(row, narrow=1):
    """The variance of the hidden sum given all estimates, over that of a hard key, and the least variance of a piece given the others."""
    n, f, (v, sizes, centre, _, hidden, g, *_) = row[2], row[3], key(row)
    more = lambda p, x: sum(Fraction(x(s)) / (steps(w)[p] * narrow) for s, (w, _) in sizes.items()) + (Fraction(1, n - f) / (steps(centre)[p] * narrow) if centre else 0)
    thin = 1 if sizes else narrow  # with no estimate the control narrows the pieces
    return ([1 / (1 / (hidden * steps(v)[p] * thin) + more(p, lambda s: Fraction(comb(g, s)**2, comb(n - f, s)))) / RHO[p] for p in (0, 1)],
            min(1 / (Fraction(1, steps(v)[p]) + more(p, lambda s: comb(g, s))) for p in (0, 1)))


def whole(row):
    """The variances of the vector that the challenge multiplies beside the rests, in units: the sum of all pieces, or of the centre noises."""
    v, _, centre, pieces, *_ = key(row)
    return [float(pieces * STOCK)] * 2 if v is None else [float((row[2] * x if centre else pieces * y) / 2**20) for x, y in zip(steps(centre or 1), steps(v))]


def turns(row):
    """(share of blocks in which the busiest holder is active, share in which it is a signer, active sets of a pool), with helpers online."""
    kind, t, n, f, a = row[:5]
    if kind == "teams":
        load = 1 / min(TEAMS[n, a])
        return load, load + (1 - load) * (t - a) / (n - a), 1
    return (a / t, 1, 1 if a == t else t) if kind == "ramp" else (2 / 3, 1, 6)


def family(row):
    """The holders of each piece, and one active set for each rest with its weights, on teams and on pairs and a triangle."""
    kind, _, n, f, a = row[:5]
    if kind == "teams":
        return np.eye(a)
    if kind == "ramp":
        return np.eye(n)
    sides = list(combinations(range(3), 2))
    corner = [[0] * (f - 1) + [(i in s) / ((i in s) + (j in s) or 1) for s in sides] for i in range(3) for j in range(3) if i != j]
    return np.concatenate([np.eye(f - 1, f + 2), corner])
