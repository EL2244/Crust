#!/usr/bin/env python3
"""The conditions that proofs/glaze-joined.md reads: the constants of the test, the relation, the argument, the pick, the responses
and the pool, and then the figures of each row. Each part has a control that must fail.
Run: python3 glaze_joined_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on four cores)

The rows and the programs for budget, slack, ripple and key check are in _glaze_joined.py. The precision of the samplers comes from
glaze_samplers.py and rime/sampler.py, as in glaze_centred_rows.py, with one more rounding for the factor of the widening.
"""
import random
from multiprocessing import Pool

from scipy.special import ive, log_ndtr

import glaze_centred_rows as centred
from _glaze_joined import *

failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


# ---- 1. the test
def row_error(s, g, dmax, reach):
    """The two values of Lemma J1 of proofs/glaze-lean.md for one row, at the best t."""
    b2, best = (reach * g * s * NORM) ** 2, (9.0, 0.0, 0.0)
    w = sqrt(b2) * np.exp(np.linspace(-0.5, 8, 1500))
    e, c = np.exp(b2 / (2 * w * w)), w * sqrt(2 * math.pi) / P
    for t in np.arange(2.5, 9, 0.05):
        q = 1 - dmax * t / (math.pi * s)
        if q > 0.05:
            tau = (exp(-t * t / 2) + 771 * exp(-math.pi ** 2 * s * s / 2)) * (1 + c)
            x = np.exp(np.linspace(log(P) / 2, log(t * P / (math.pi * s)), 61))
            second = max((e * (c + w / (s * a) + (b / P + 1 / (s * sqrt(2 * math.pi))) / q + tau)).min() for a, b in zip(x, x[1:]))
            first = (e * (1 / (dmax + 1) + c + tau)).min()
            best = min(best, (max(first, second), first, second))
    return best


def clip(m, g, big):
    x = np.linspace(0.5, g - 0.6, 8000)
    x = x[x * x + x < g * g]
    return float((x * np.log(x) - (1 + x) * np.log(1 + x) - x * log(big) - m / 2 * np.log(1 - (x * x + x) / g ** 2)).min() / LN2)


def test(m, s, g, big, dmax, reach=1.1):
    mp.mp.dps = 40
    z = mp.fsum(mp.exp(-mp.mpf(x) ** 2 / (2 * s * s)) for x in range(-40 * s, 40 * s + 1))
    lack = 2 ** 32 - sum(int(mp.floor(mp.exp(-mp.mpf(x) ** 2 / (2 * s * s)) / z * 2 ** 32)) for x in range(-12 * s, 12 * s + 1))
    factor, (top, a, b) = -257 * m * log2(1 - lack / 2 ** 32), row_error(s, g, dmax, reach)
    kept = stats.chi2.cdf(reach ** 2 * m, m) - 2 * m * stats.norm.sf(4)
    return dict(error=m * log2(top) + factor, rows=(-log2(a), -log2(b)), clip=clip(m, g, big) + factor, kept=kept, lack=lack, sigma=g * s * NORM)


M, BIG = 70, 6.5
TEST = test(M, 32, 60, BIG, 6)
TRIALS = 2 * BIG / TEST["kept"]


# ---- 2. ranges and shells
def weights(r):
    return [(r + 2 ** i) >> (i + 1) for i in range(r.bit_length())]


def greedy(x, w):
    for y in w:
        x -= y if x >= y else 0
    return x == 0


def named(j, j2, shift, shift2, product=True):
    """The shells s for which the one-hot vector at s meets the equations on the indices."""
    back = lambda s, d: (s - d) % 32
    return [s for s in range(63) if (back(s, shift) if s < 31 else back(31, shift)) == j and (s < 31 or not product or back(s - 31, shift2) == j2)]


# ---- 3. the pool
KIND_PAIRS = {"one": [(0, 0), (0, 1)], "pair": [(0, 0), (1, 1), (0, 1)], "base": [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2), (2, 3)],
              **{name: [(0, j) for j in range(k + 1)] for name, k in (("three", 3), ("four", 4), ("five", 5))}}
inv = lambda x: pow(x, P - 2, P)


def comb_value(points, j, plant=False):
    """The comb at the index j by the tree of products, and how often each sign past the first three serves."""
    bits, used = points.bit_length() - 1, {}
    sign = [1 if j >> i & 1 else -1 for i in range(bits)]
    c = COEFFICIENTS[points]
    form = lambda t: sum(c[t | u] * math.prod(sign[i] for i in range(3) if u >> i & 1) for u in range(8))

    def merge(x, s, y):
        used[s] = used.get(s, 0) + 1
        return (x + sign[s] * y) % P
    if points == 64:  # sign 3 out: leaves by sign 5, then sign 4; sign 3 in: leaves by sign 4, then sign 5
        low = [merge(form(x << 4), 5, form(x << 4 | 32)) for x in range(2)]
        high = [merge(form(8 | x << 5), 4, form(8 | x << 5 | 16)) for x in range(2)]
        return merge(merge(low[0], 4, low[1]), 3, merge(high[0], 4 if plant else 5, high[1])), used
    level = [merge(form(g), v, form(g | 1 << v)) for b in range(2) for x in range(2) for z in range(2)
             for g, v in [(x << 4 | z << 6, 5) if b == 0 else (8 | x << 5 | z << 6, 4)]]
    level = [merge(level[2 * u], 6, level[2 * u + 1]) for u in range(4)]
    return merge(merge(level[0], 4, level[1]), 3, merge(level[2], 4 if plant else 5, level[3])), used


COEFFICIENTS = {n: [sum((-1) ** bin(~j & s & n - 1).count("1") * COMBS[n][j] for j in range(n)) * inv(n) % P for s in range(n)] for n in COMBS}


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] % P), None)
        if pivot is not None:
            rows[r], rows[pivot] = rows[pivot], rows[r]
            f = inv(rows[r][col])
            rows = [x if i == r else [(a - x[col] * f * b) % P for a, b in zip(x, rows[r])] for i, x in enumerate(rows)]
            r += 1
    return r


def free_pads(h, split, rng=random.Random(1)):
    """How many of the 4 (h - 1) free pads on the four E of a quartet stay free, given the link shares of h honest parties."""
    pairs = [(i, l) for i in range(h) for l in range(i + 1, h)]
    toss = lambda: [[rng.randrange(P) for _ in range(4)] for _ in range(4)]
    lam = [toss() for _ in range(h)] if split else [toss()] * h
    sign = lambda i, pair: (i == pair[0]) - (i == pair[1])
    shown = [[sign(i, x) * (lam[i][t][j] if t < 4 else t == j + 4) for x in pairs for t in range(8)] for i in range(h) for j in range(4)]
    pads = [[sign(i, x) * (t == p) for x in pairs for t in range(8)] for i in range(h) for p in range(4)]
    return rank(shown + pads) - rank(shown)


# ---- 4. one row
ANGLE = np.linspace(-1.2, 1.2, 6001)
U, LOG_W = np.sin(ANGLE), 255 * np.log(np.cos(ANGLE)) - logsumexp(255 * np.log(np.cos(ANGLE)))


def log_density(x, b, t):
    """The exact density of one uncut widened score."""
    lam, u = b * b / t / t, (constant(b, t) + b * b / (2 * t) - x) * 2 / t
    v = np.where(u > 0, u, 1.0)
    with np.errstate(divide="ignore"):
        out = -LN2 - (np.sqrt(v) - sqrt(lam)) ** 2 / 2 + 63.75 * np.log(v / lam) + np.log(ive(127.5, np.sqrt(lam * v))) + log(2 / t)
    return np.where((u > 0) & np.isfinite(out), out, -1e9)


def shifted(b, t, by):
    """log2 of the factor by which a shift raises either tail of one score, read at a tail of 2^-300."""
    dx = b / 2000
    x = np.arange(-70 * b, 40 * b, dx)
    f = log_density(x, b, t)
    high, low = np.logaddexp.accumulate(f[::-1])[::-1] + log(dx), np.logaddexp.accumulate(f) + log(dx)
    i, j = np.argmax(high < -300 * LN2), np.argmax(low > -300 * LN2) - 1
    assert j > 10
    return max(np.interp(x[i] - by, x, high) - high[i], np.interp(x[j] + by, x, low) - low[j]) / LN2


def third_part(r):
    """log2 of a floor on the chance that a round for f_3 accepts, from min(1, e^x) >= e^x - e^(2x)/4."""
    b, t, level, c = r.big_b, r.wide, r.level / 1000, constant(r.big_b, r.wide)
    dev, x = sqrt(math.pi / 2) * BETA * b * 2.0 ** -13, BETA * b * U
    dither = lambda lo, hi: np.logaddexp(2 * (hi * dev) ** 2 + log_ndtr(2 * hi * dev), 2 * (lo * dev) ** 2 + log_ndtr(-2 * lo * dev))
    least = min(c - t * lo * lo / 2 for lo in LOW)
    most = max(logsumexp(2 * (np.clip(x / t, lo, hi) * x - t * np.clip(x / t, lo, hi) ** 2 / 2) + LOG_W) + dither(lo, hi) for lo, hi in zip(LOW, HIGH))
    rad = np.concatenate([np.linspace(ENDS[0] - 6, ENDS[0], 3001), np.linspace(ENDS[-1], ENDS[-1] + 6, 3001)])
    w = stats.chi.logpdf(rad, 257)
    w = np.concatenate([w[:3001] - logsumexp(w[:3001]), w[3001:] - logsumexp(w[3001:])]) - LN2
    one, two = logsumexp(w + c - t * rad * rad / 2), logsumexp(w + 2 * (c - t * rad * rad / 2) + 4 * b * b * rad * rad / 514)
    best = []
    for h in r.honest:
        e1 = (r.signers - h) * least + one - level
        e2 = (r.signers - h) * (most + 2 * (c + row_margin(r))) + two + (h - 1) * float(honest_mgf(2.0, b, t)) + R1 * R1 - 2 * level
        best.append(log2(max(0.99 * (exp(e1) - exp(e2) / 4) - 2.0 ** -r.chain, 1e-300)))
    return min(best)


def density(b, t, points):
    """The bound of Lemma 5 (c) on the density of v_H given one radius, over exp(-v_H)."""
    e = np.sort(np.array(COMBS[points]) * UNIT)
    gap, out = np.diff(np.append(e, e[0] + LN2)).min(), 0
    for x in np.linspace(ENDS[0], ENDS[-1], 300):
        th = constant(b, t) - t * x * x / 2 + b * x * U
        out = max(out, (exp(logsumexp(th + LOG_W)) / gap + exp((th + LOG_CU + 127 * np.log1p(-U * U)).max()) / (b * x)) / points)
    return out


def curvature(b, t, points):
    """log2 of the sum 2 sum |c_k| (1 + phi_k) M_k at v = 1, with a bound for the terms past the last index."""
    a = (PHI * t / (1 + t)) ** 2
    e = -PHI ** 2 * b * b / (2 * (1 + t) ** 3 * (1 + a))
    return float(np.logaddexp(logsumexp(LN2 + log_c(points) + np.log1p(PHI) - 257 / 4 * np.log1p(a) + e), log(2e3 * ((1 + t) / t) ** 2) + e[-1]) / LN2)


def honest_failure(r, slack=None):
    m0, s, b = r.derived
    edge = (((CUT * r.n1 + CUT // 2) / (b * NORM) - 7.743 - 2 ** (13 - 16.2)) / 2 ** 13 * NORM - sqrt(257) / 2) / 4096
    lean = float(mp.log(mp.betainc(mp.mpf(1) / 2, 128, mp.mpf(edge) ** 2, 1, regularized=True), 2))
    part = slack_fails(r.big_b, s / 2 ** 64, m0, r.wide, (slack or r.slack) * UNIT)
    return part, log2(sum(2.0 ** (x + 200) for x in (part, lean, 1 - 2 * 7.743 ** 2 / LN2, -189.7))) - 200, edge


def figures(r):
    budget, hs, level = row_budget(r), list(r.honest), r.level / 1000
    theta, tails = r.big_b * sqrt(r.t - 1) / 40, [budget.tails(level, r.chain, h) for h in hs]
    fails, cheaters = key_fails(r), r.t - 1
    return dict(z=budget.total(level, r.chain, hs), parts=budget.parts(level, r.chain, hs[0]), lower=budget.total(level - 0.05, r.chain, hs[:1]),
                again=(row_budget(r, line=3.0).total(level, r.chain, hs[:1]), row_budget(r, nodes=80).total(level, r.chain, hs[:1])),
                short=budget.total(level, r.chain - 2, hs[:1]), wrap=max(x[0] for x in tails), deep=max(x[1] for x in tails),
                rounding=cheaters - theta ** 2 / (2 * cheaters * (HIGH[-1] * BETA * r.big_b * 2.0 ** -14) ** 2) / LN2, theta=theta,
                shift=shifted(r.big_b, r.wide, 2 * theta), third=third_part(r), density=density(r.big_b, r.wide, r.comb),
                curve=curvature(r.big_b, r.wide, r.comb), ripple=row_ripple(r), failure=honest_failure(r),
                key=fails(r.big_b), tighter=fails(r.big_b * 0.99)[0])


if __name__ == "__main__":
    print("1. The test of shortness, (m; s; g; M) = (70; 32; 60; 6.5), d_max = 6, bound 1.1 sigma sqrt(m)")
    x = TEST
    check(x["error"] <= SHORT + 0.05 and x["clip"] <= -85 and 4 * x["sigma"] < 2 ** 25 and 12 * sqrt(P) < P,
          "error 2^%.2f (bits per row %.3f and %.3f), clip 2^%.2f, %.2f trials, the table lacks %d of 2^32, entries of 26 bits, min-entropy of y %.0f bits, the cap of 2^12 fails at 2^%.0f"
          % (x["error"], *x["rows"], x["clip"], BIG / x["kept"], x["lack"], M * log2(x["sigma"] * sqrt(2 * math.pi)), 4096 * log2(1 - x["kept"] / BIG)))
    a, b, c = test(68, 32, 60, BIG, 6), test(M, 32, 60, 5.5, 6), test(101, 32, 60, 8, 3, 1.05)
    check(a["error"] > -192 and b["clip"] > -80 and abs(c["error"] + 201.9) < 0.1 and abs(c["clip"] + 82.4) < 0.1,
          "controls: 68 rows give 2^%.1f, M = 5.5 a clip of 2^%.1f; the test of glaze-lean.md returns 2^%.1f and 2^%.1f" % (a["error"], b["clip"], c["error"], c["clip"]))
    env = centred.S[3]
    one = 2.0 ** -95 * 1.0001 + env["d_round"] + env["shifts"](0, x["sigma"] * 2.0 ** -78 + 2.0 ** -64)[1] + env["D_CONV"]
    trial = M * one + 2.0 ** -88
    coarse = env["shifts"](0, x["sigma"] * 2.0 ** -60)[1]
    check(trial <= 2.0 ** -87.3 < coarse, "programs, at order 2^14: an entry of y (a normal value at 80 bits, then the rounding of deviation 16) 2^%.2f, a trial with its coin at 2^-88 2^%.2f;"
          " control, a normal value within 2^-60: 2^%.1f an entry" % (log2(one), log2(trial), log2(coarse)))

    print("2. The relation")
    top, op = max(ROWS[0]._replace(b5=b).derived[2] for b in range(2500, 15701)), 2 ** 13 * (1 + 2.0 ** -16) + 257
    cut = lambda d, n1: d * (CUT * n1 + CUT // 2 + op * top * NORM) / P
    n1 = up(top * 25998000, CUT)
    check(top <= 45200 and cut(6, n1) < 1 < min(cut(7, n1), cut(6, 2 ** 21)), "largest b %d; the cut at d = 6 takes %.4f P; controls, d = 7 %.3f and 22 plain bits on n_1 %.3f" % (top, cut(6, n1), cut(7, n1), cut(6, 2 ** 21)))
    length = 60 * (29524 + 59 * 364) ** 2 + 196 * (60 * 364) ** 2
    sides = 4 * (top ** 2 + length + 2 ** 17) + 2 ** 36
    check(36 * NORM ** 2 < P and sides < P < 4 * 256 * (60 * 2 ** 14) ** 2, "the norm of a takes %.5f P; the sides of 4 (b^2 - |kappa c|^2 - x) = (x + x')^2 take %.4f P; control, entries of kappa of 15 bits pass P"
          % (36 * NORM ** 2 / P, sides / P))
    rng = random.Random(2)
    ends = [728, 59048, 2 ** 13 - 1, 2 ** 17 - 1, 2 ** 20 - 1] + [2 * x for r in ROWS + NARROWER for x in (r.n1, r.slack)]
    good = all(sum(weights(r)) == r and all(greedy(v, weights(r)) for v in range(r + 1)) for r in list(range(1, 600)) + ends[:4])
    good = good and all(sum(weights(r)) == r and all(greedy(v, weights(r)) for v in [0, 1, r - 1, r] + [rng.randrange(r) for _ in range(3000)]) for r in ends)
    check(good and max(len(weights(2 * r.n1)) for r in ROWS) <= 22 and max(len(weights(2 * r.slack)) for r in ROWS) <= 33 and not greedy(729, weights(728)),
          "halved weights sum to R and reach each value of [0, R], in at most 22 places for n_1 and 33 for the slack; control, 729 is out of reach at R = 728")
    share = lambda j, j2, product: max(sum(s in named(j, j2, a, b, product) for a in range(32) for b in range(32)) / 1024 / CHANCE[s] for s in range(63))
    values = [(j, j2) for j in (0, 7, 31, 32, P - 1) for j2 in (0, 30, 33)]
    check(all(len(named(j, j2, a, b)) <= 1 for j, j2 in values for a in range(32) for b in range(32)) and max(share(*v, True) for v in values) == 1 and share(7, 30, False) == 32,
          "the indices name at most one shell, each with at most its due chance; control, with no equation on j' a part of the top has 32 times its chance")

    print("3. The argument: log2 of the errors per hash call (degree test, combinations, points, positions, shortness), their sum, bytes")
    for name, (size, errors, total, shape) in (("a block", block()), ("the key block", key_block())):
        check(total <= -192.6 and (name == "a block" or size + 48 * (MOST_NODES - nodes(21, 2 ** 14)) <= KEY_PROOF), "%s: %d rows, %d columns, %d a layer, d_0 %d; %s; sum %.2f; %.0f B: %s"
              % (name, shape["rows"], shape["nu"], shape["nc"], shape["d0"], " ".join("%.1f" % e for e in errors), total, size, ", ".join("%s %.0f" % v for v in shape["parts"].items())))
    print("      own positions 2^%.1f; a leaf under the blind column 2^%.1f; the longest proofs have %.0f and %.0f B" % (-14 - lb(2 ** 14, 21), -17 * log2(P),
          *(x[0] + 48 * (MOST_NODES - nodes(21, 2 ** 14)) for x in (block(), key_block()))))
    check(min(block(q=20)[2], block(eta=16)[2], block(work=(0, 14))[2], block(work=(8, 12))[2]) > -192,
          "controls: 20 positions %.1f, 16 tests %.1f, no work on the points %.1f, 12 bits on the positions %.1f" % (block(q=20)[2], block(eta=16)[2], block(work=(0, 14))[2], block(work=(8, 12))[2]))

    print("4. The pick and the responses")
    least = (1 - (1 - 0.208) ** 1024) / (256 * 0.208)
    loop = lambda rounds, pi: rounds * log2(1 - pi * (1 - 1 / Q) ** 2048 / 1024)      # an image has no coefficient q - 1: the share on ML-DSA-87, the smaller one
    check(loop(2 ** 23, least) < -221 < loop(2 ** 22, least) and loop(2 ** 26, 1 / 256) < -369,
          "least mass of a pick %.5f at a share of 0.208; 2^23 rounds fail at 2^%.1f (control, 2^22: 2^%.1f); 2^26 rounds at any share 2^%.1f; a void attempt 2^%.0f"
          % (least, loop(2 ** 23, least), loop(2 ** 22, least), loop(2 ** 26, 1 / 256), 1024 * log2(1 - 0.196)))
    fresh = lambda k: 14 + 10 * log2(512 * k + 1) + 256 * (k - 1) * log2(129 / 2048)
    check(fresh(6) < -4970 and fresh(8) < -7000, "a given string is an input with chance 2^%.0f on ML-DSA-65 and 2^%.0f on ML-DSA-87" % (fresh(6), fresh(8)))
    prime, rest = 2 ** 20 - 3, 2 ** 80 % (2 ** 20 - 3)
    moment = lambda bits: log2(2 ** 13 * (prime / 2.0 ** bits) ** 2 / 4 * 1.001)
    check(all(prime % d for d in range(2, 1025)) and 2 * (2 ** 19 - 120) - 1 <= prime and moment(80) <= -105.1 < moment(64) and math.gcd(2 ** 20, 2520) > 1,
          "1,048,573 is prime and holds the box; a mask of 80 bits costs 2^%.1f a value; controls, 64 bits 2^%.1f, and 2^20 shares a factor with the scale 2,520" % (moment(80), moment(64)))

    print("5. The pool")
    sums = {k: centred.L["row_sums"](KINDS[k][0], v) for k, v in KIND_PAIRS.items()}
    check(max(map(max, sums.values())) <= CAPS[2] and all(len(v) == KINDS[k][1] for k, v in KIND_PAIRS.items()), "rows of B^2: " + ", ".join("%s %s" % v for v in sums.items()))
    for points, uses in ((128, {3: 1, 4: 5, 5: 5, 6: 4}), (64, {3: 1, 4: 3, 5: 3})):
        check(all(comb_value(points, j) == (COMBS[points][j], uses) for j in range(points)) and any(comb_value(points, j, True)[0] != COMBS[points][j] for j in range(points)),
              "the tree gives the comb of %d at each index, with the twins %s; control, one sign exchanged misses it" % (points, uses))
    check(all(free_pads(h, False) == 4 * (h - 1) > free_pads(h, True) for h in (2, 3, 5)), "free pads on the four E of a quartet at h = 2, 3, 5: %s; control, a toss each: %s"
          % ([free_pads(h, False) for h in (2, 3, 5)], [free_pads(h, True) for h in (2, 3, 5)]))
    seen = [(t, n, a, s, (pool(t, 2 * a, n, 128, "mac")[0] - pool(t, a, n, 128, "mac")[0]) / a) for t, n, a, s in ((8, 13, 16380, 1437.1), (12, 16, 16380, 1583.8), (16, 19, 16300, 1729.3), (20, 21, 16280, 1834.5))]      # bytes-attempt in benchmarks/rows/glaze-engine.jsonl
    check(all(abs(x[3] + 24 - x[4]) < 1 for x in seen), "control, the count returns the bytes sent per attempt of the built pool, the engine's measured bytes and 24 for the links: " + ", ".join("%.0f" % x[4] for x in seen))

    every = ROWS + NARROWER
    widths = sorted({v for r in every for v in r.variances})
    with Pool(4) as workers:
        jobs = workers.map_async(figures, every, 1)
        d = dict(zip(widths, workers.map(centred.divergence, [(v, 0) for v in widths], 1)))
        jobs = jobs.get()
    key, sizes = centred.load("glaze_key.py"), ((7, 10), (13, 19), (17, 25))

    def step(t, n, widths, sigma0, order):
        """The divergence of the grid step at this order, the least rate of its map, the price of the draws of the key, Lambda_grid and the count of estimates."""
        key["ORDER"], key["KEYS"]["here"] = order, (widths, (1792, 2048))
        alpha, noise = keys.read(keys.ROWS[t, n])
        vectors = [(v, comb(n - t + 1, g + 1)) for g, v in enumerate(noise)] + ([(keys.ALPHA_0, 1)] if keys.recentred(t, n) else [])
        maps = [key["summed_map"](w / 1000, s, float(alpha), [(float(v), c) for v, c in vectors], 2.0 ** -16) for w, s in zip(widths, sigma0)]
        return (sum(k * key["renyi"](x)[0] for k, x in zip((1792, 2048), maps)), min(sqrt(2 * math.pi * x.gap) * x.total.min() / 1.3 for x in maps),
                key["sampler"]([(alpha, 1)] + vectors, "here", True)[1], sum(k * x.printed for k, x in zip((1792, 2048), maps)), sum(c for _, c in vectors))

    grid = {(NARROW, *x): step(*x, NARROW, (0.9995, 0.6622), 2 ** 14) for x in sizes}
    check(max(v[0] for v in grid.values()) <= 2 ** -7.5, "6. The grid step on the key (1.0, 0.663), log2 of the divergence at 7 of 10, 13 of 19 and 17 of 25: " + ", ".join("%.2f" % log2(v[0]) for v in grid.values()))
    error = lambda v, trials: log2(3840 * (v[4] + 2) * key["gt"].DRAW / v[1] + 3840 * (1 - v[1]) ** trials)
    check(all(error(v, 4096) <= -307 and v[3] <= 1.38 for v in grid.values()), "Lambda_grid %s; least rate of the map %s; log2 of its error at 4,096 trials %s"
          % tuple(", ".join(f(v) for v in grid.values()) for f in (lambda v: "%.3f" % v[3], lambda v: "%.4f" % v[1], lambda v: "%.0f" % error(v, 4096))))
    cuts = {n: (W / 2 - P * UNIT / 2 - min(c) * UNIT, P * UNIT / 2 - W / 2 - max(c) * UNIT) for n, c in COMBS.items()}
    terms = log2(QA * (9 * 2.0 ** -165 + 2.0 ** -190) + (QA + 1) * 2.0 ** -165)
    check(all(a <= -12.1 and b >= 11.4 for a, b in cuts.values()) and terms <= -89.6, "a chain of ones meets the window only at totals under %.3f or from %.3f on (128 points), and %.3f or %.3f (64); the terms over Q_a attempts sum to 2^%.2f"
          % (*cuts[128], *cuts[64], terms))
    eps = 2.0 ** -40.5
    order = sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * eps * eps))

    def report(first, rows, found, power, most):
        print("%d. row | m_0; b; N_1; C_t in units | margin | Q_a (Z - 1): sum; its parts; on another line, more nodes | controls: level less 0.05, chain less 2 | a key fails; at 0.99 B | log2 honest failure: slack, all; control, slack less 5%%" % first)
        second, third = [], []
        for r, x in zip(rows, found):
            (m0, s, b), (v1, v2, v0), (c1, c2), h = r.derived, r.variances, r.sizes, r.honest[-1]
            s1, s2, s0, omega, goal = sqrt(v1), sqrt(v2), sqrt(v0), sqrt(r.omega2), 0.005 if r.signers > r.t else 0.015
            less = honest_failure(r, round(0.95 * r.slack))[1]
            check(x["z"] <= 0.274 < min(x["lower"], x["short"]) and max(abs(y / x["z"] - 1) for y in x["again"]) < 1e-3 and x["key"][0] <= goal + 3 * x["key"][1] and x["tighter"] > 2 * goal and x["failure"][1] <= -165 < less,
                  "%d %s | %d; %d; %d; %d | %.5f | %.4f; %.4f, %.4f, %.4f; %.4f, %.4f | %.2f, %.3g | %.4f +- %.4f; %.2g | %.2f, %.2f; %.1f"
                  % (r.no, r.name, m0, b, r.n1, round(constant(r.big_b, r.wide) / UNIT), row_margin(r), x["z"], *x["parts"], *x["again"], x["lower"], x["short"], *x["key"], x["tighter"], *x["failure"][:2], less))
            n0 = c1 * d[v1] + (c2 - 256) * d[v2] + 256 * d[v0] + 2 * 2.0 ** -118.1
            env["info"][r], env["n0"][r] = (s1, s2, omega, r.big_b), n0
            dg, e1, e2, _, _ = env["errors"](r)
            spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
            e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot
            each = env["asked_price"]([r])
            asked = h * QA * max(each, 2.0 ** -80.8) + comb(h, 2) * QA * c1 * 2.0 ** -105.1 + 2.0 ** -73.9
            tests = h * QA / r.k
            lz = tests * TRIALS * (2.0 ** TEST["clip"] / (BIG - TEST["kept"]) + trial)
            tau = 3 if r.comb == 128 else 8
            loss = x["z"] / LN2 + 2 * 192 / order + 2.0 ** -13 * tau * h / LN2 + (asked + lz) / LN2 + 192 / 2 ** 14 + log2(1.0003)
            loss += grid[r.widths, r.t, r.n][0] / LN2 + 192 / power if r.fmt == F87 and r.n > r.t else 0
            lattice = s1 / s2 * sqrt((log(2 * (c1 + c2)) + 176 * LN2) / math.pi)
            word = log2(b * sqrt((1 / r.fmt.tau + sqrt(254) / r.fmt.spread) / (1 - omega ** 2))) + 108
            short = 765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * (1 / r.fmt.tau + sqrt(254) / r.fmt.spread)
            lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * (short / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
            entry = log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau))
            score = (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P
            second.append((x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -30
                           and max(x["shift"], -x["third"]) <= 12.4 and 1.004 * x["density"] * 1.05 <= tau,
                           "%d | %.5f | %.2f; %.0f | %.0f; %.0f | %.5f; %.0f | %.2f; %.2f | %.3f | %.1f | %.4f"
                           % (r.no, math.floor(1e5 * r.omega2) / 1e5, *x["ripple"], x["wrap"], x["deep"], x["theta"], x["rounding"], x["shift"], -x["third"], x["density"], x["curve"], score)))
            c, p = layout(4 * up(r.blocks * r.k, 4), r.chain, r.comb, "inside")[:2]
            third.append((s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44
                          and n0 <= 2.0 ** -81.1 and asked <= 0.021 and word < 124 and entry < 21 and lack < -23 and loss < most and c <= CAPS[0] and p <= CAPS[1],
                          "%d | %.0f; %.0f; %.0f | %.2f; %.2f; %.2f; %.2f | %.2f; %.1f; %.1f; %.1f | %.4f; %.4f | %.3f | %d; %d, %d"
                          % (r.no, s1, s2, s0, log2(e1), log2(e2), log2(n0), log2(each), log2(s / 2 ** 64 * sqrt(1 + r.wide)), word, entry, lack, asked, lz, loss, r.blocks, c, p)))
        print("%d. row | omega^2, down | log2 eps[2]; event B | log2 tails; terms K < -40 | theta; log2 rounding past it | log2 ratio for f_1 and f_2; for f_3 | density | log2 curvature sum | m_0 r n_1 + m_1 r^2 over P" % (first + 1))
        for y in second:
            check(*y)
        print("%d. row | sigma_1; sigma_2; sigma_0,0 | log2 eta_1; eta_2; n_0; price of an attempt | log2 S sqrt(1 + t); largest word of the key check; largest entry of a rest; what kappa may lack of one unit above its target | Lambda_s; Lambda_z with its programs | loss, bits | blocks; ciphertexts, pairs" % (first + 2))
        for y in third:
            check(*y)

    report(7, ROWS, jobs, 2 ** 14, 0.5)
    by, draw = {r.no: r for r in ROWS}, np.random.default_rng(3)
    plain = lambda r, more: r.rests * np.mean([(needs(sum(w * draw.standard_gamma(a, (50000, 128)) for a, w in gamma_weights(r, more)), r) > r.big_b ** 2).mean() for _ in range(8)])
    x, y, z = plain(by[206], 1.0), plain(by[206], 1.01), jobs[5]["key"][0]
    check(abs(x / z - 1) < 0.16 < abs(y / z - 1), "controls: plain sampling of 400,000 rests on row 206 gives %.4f for a failed key, and %.4f at 1%% more variance" % (x, y))
    a, b, c = row_ripple(by[203], d0=by[203].d0 - 8), row_ripple(by[214], h=1), row_ripple(by[203]._replace(comb=64))
    check(min(a[0], b[0], c[0]) > -40.5, "controls: eps[2] is 2^%.1f on row 203 at a D_0 less 0.0008, 2^%.1f on row 214 with one factor, 2^%.1f on row 203 with the comb of 64" % (a[0], b[0], c[0]))
    x = Budget(17, 0.0806, 0.0, 0.0038, 128, 14).total(3.175, 15, [1]), Budget(17, 0.08063, 174 * STEP, 0.0038, 128, 14).total(3.149, 15, [1]), ripple(0.01884, 397 * STEP, 0.09123, 0.0169, 128)
    check(abs(x[0] - 0.2245) < 1e-3 and abs(x[1] - 0.2235) < 1e-3 and abs(x[2][0] + 40.71) < 0.02 and abs(slack_fails(0.157, 6 * 2 ** 21 / (63 * LN2), 63, 0, (2 ** 31 - 1) * UNIT, 14) + 165.46) < 0.05,
          "controls: the programs return 0.225 and 0.224 at 17 of 25 on ML-DSA-87 (plain and widened), 2^-40.71 at 5 of 7 and 2^-165.46 on the lean scale")
    wide = by[213].t - 1 - 0.01 ** 2 / (2 * (by[213].t - 1) * (HIGH[-1] * BETA * by[213].big_b * 2.0 ** -14) ** 2) / LN2
    check(wide > -100 and shifted(by[207].big_b, by[207].wide, 0.02) > 12.4 and not fits(4 * SLOTS, 15, 128, "inside"),
          "controls: a cut of 0.01 on the roundings fails at 2^%.0f on row 213, a shift of 0.02 costs 2^%.1f on row 207, and four layouts at a chain of 15 pass the caps" % (wide, shifted(by[207].big_b, by[207].wide, 0.02)))
    print("10. A narrower key, of widths (0.7, 0.45)")
    less = (700, 450)
    grid.update({(less, *x): step(*x, less, (0.6995, 0.4498), 1024) for x in sizes})
    mine, wide_gap = [grid[less, t, n] for t, n in sizes], step(17, 25, less, (0.6993, 0.4489), 256)[0] / LN2 + 192 / 256
    high = step(17, 25, less, (0.6995, 0.4498), 2048)[0]
    check(max(v[0] for v in mine) / LN2 + 192 / 1024 < 0.5 < wide_gap - 192 / 256 and high > 1 and log2(3840) + 2 ** 14 * log2(1 - min(v[1] for v in mine)) < -307 and max(v[2] for v in mine) <= -80,
          "the grid step at the deviations (0.6995, 0.4498) and order 1,024, at 7 of 10, 13 of 19 and 17 of 25: divergence %s nat, %s bit at 2^-192; least rate %.3f, so 2^14 trials fail at 2^%.0f;"
          " draws of the key %s; controls, (0.6993, 0.4489) at order 256 cost %.2f bit, and order 2,048 gives %.0f nat"
          % (", ".join("%.3f" % v[0] for v in mine), ", ".join("%.3f" % (v[0] / LN2 + 192 / 1024) for v in mine), min(v[1] for v in mine),
             log2(3840) + 2 ** 14 * log2(1 - min(v[1] for v in mine)), ", ".join("2^%.1f" % v[2] for v in mine), wide_gap, high))
    check(all(error(v, 2 ** 14) <= -307 < error(v, 4096) for v in mine), "Lambda_grid %s nat; least rate of the map %s; log2 of its error at 2^14 trials %s; control, at 4,096 trials %s"
          % tuple(", ".join(f(v) for v in mine) for f in (lambda v: "%.0f" % v[3], lambda v: "%.4f" % v[1], lambda v: "%.0f" % error(v, 2 ** 14), lambda v: "%.0f" % error(v, 4096))))
    mass = lambda v: 1 / sum(exp(-x * x / (2 * v)) for x in range(-20, 21))
    guess = lambda p: min(np.logaddexp2(lb(256, j) + 7 * (256 - j) * log2(p), 8 * (j + 1) * log2(2 ** 14 / Q)) for j in range(1, 60)) / 2
    own = [log2(2 * (m - 1) * 3840) + key["log2_vartheta"](100 / m * 0.45 ** 2 / 2) for m in (7, 9)]
    check(guess(mass(0.49)) < -511 and guess(0.4) < -968 and guess(0.7) > -511, "largest mass in the first part %.3f, so a guess of t_1 has chance 2^%.0f; controls, a mass of 0.4 gives 2^%.0f and 0.7 gives 2^%.0f;"
          " in key generation Lambda_0 is under 2^%.1f at 13 of 19 and 2^%.1f at 17 of 25" % (mass(0.49), guess(mass(0.49)), guess(0.4), guess(0.7), *own))
    report(11, NARROWER, jobs[len(ROWS):], 1024, 1.0)
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
