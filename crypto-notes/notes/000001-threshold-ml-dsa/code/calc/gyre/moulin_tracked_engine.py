#!/usr/bin/env python3
# python3 calc/gyre/moulin_tracked_engine.py   (from code/)
# The engine of specs/moulin-tracked.md (section 5 and the appendix): the counts of each circuit, the rule that gives the modulus,
# the widths, the ranges and the bounds from these counts, and the conditions that the proof puts on them.
# A further part splits the dithers of Table 1 there and bounds their smoothing, as calc/moulin/params.py does.
# The last part bounds the chance that the designated party of a run stops on a range (proofs/moulin-tracked.md, section 3).
# It takes masks and noises as Gaussian, with a factor for the coset of the noise.
from collections import namedtuple
from fractions import Fraction as Fr
from functools import lru_cache
from math import ceil, comb, erfc, exp, floor, gcd, log, log2, pi, sin, sqrt

import numpy as np
from mpmath import iv, mp, mpf

q = 8380417
P = 240 * q * 2**13 + 1
n = 16384                                     # degree of the ring
up = lambda a, b: -(-a // b)
lg = lambda x: log2(Fr(x).numerator) - log2(Fr(x).denominator)

# Counts of a circuit. vectors: random vectors, without the three spare ones. uses: products that one vector enters
# (a square counts four). degree, beside: bounds on the product of the two vectors' numbers of checked products, for two
# vectors that are never squared and for a pair with a squared one. squares: a bound on the sum, over checked openings
# of one ring element, of the squared number of products.
Counts = namedtuple("Counts", "parties vectors uses degree beside squares")
noisy = {}  # for a batch of the first format: ring elements that open under noise, squares of secret signs, blocks


def carry_bits(T):
    return next(b for b in range(1, 20) if T / 2 + 2 ** (b - 4) < 2 ** (b - 1))


def batch(T, blocks, polys, cells, admitted):
    planned = 84480 // (256 * polys) * blocks
    candidates = planned + planned // 10 + 8            # candidates for the mask r
    coordinates, groups = 84480 * blocks, up(planned, 64)
    pairs, products = 298, 668 if cells == 120 else 605  # for one candidate
    tagged, keys = candidates * (18 + cells - gcd(cells, admitted)), 5 * T
    shape = lambda g: (up(keys, g), up(tagged, n // g))
    cost = lambda a, b: 144 * (a + b) + (carry_bits(T) + 16) * a * b
    for_keys, for_tagged = shape(min(range(1, min(keys, n) + 1), key=lambda g: (cost(*shape(g)), g)))
    masks = up(133 + candidates + 6 * planned, n)
    wires = [14 * coordinates + 124 * candidates] + 8 * [coordinates]               # signs, bits and steps of the nonce
    wires += [polys * groups * n, polys * n, groups * n, 3 * n, masks * n]          # masks of x, s and u; MAC key; other masks
    wires += 2 * [pairs * candidates] + 2 * [products * candidates] + [(pairs + products) * candidates]
    wires += [for_keys * n, for_tagged * n]                                         # label keys and tagged values
    vectors = sum(up(w, n) for w in wires)
    c = Counts(T, vectors, max(groups * (polys + 1) + masks, for_keys, for_tagged, 5), groups, 1, vectors + polys**2 * groups)
    checked = [wires[0]] + 8 * [coordinates] + 3 * [pairs * candidates] + [products * candidates, groups * n]
    if polys == 11:
        noisy[c] = (sum(up(x, n) for x in checked) + 3 * (groups * (polys + 1) + masks) + for_keys * for_tagged,
                    18 * coordinates + (124 + 2 * pairs) * candidates, blocks)
    return c


def shapes():
    for largest, cells, admitted in [(16, 120, 72), (32, 120, 60), (64, 120, 60), (128, 60, 30)]:
        yield from (batch(T, b, 11, cells, admitted) for T in range(2, largest + 1) for b in range(1, 9))
    second = lambda T: (120, 72) if T <= 16 else (120, 60) if T <= 64 else (60, 30)
    yield from (batch(T, b, 15, *second(T)) for T in range(2, 129) for b in range(1, 9))
    yield from (Counts(N, 600, 40, 4, 1, 600) for _ in range(5) for N in range(2, 129))  # key generation, five sets


def is_prime(x):
    d, s = x - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    return all(pow(a, d, x) == 1 or any(pow(a, d << r, x) == x - 1 for r in range(s)) for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37))


@lru_cache(None)
def prime_below(top, taken):
    x = (top - 1) // (2 * n) * (2 * n) + 1
    while not is_prime(x) or x in taken or x == P:
        x -= 2 * n
    return x


# A proved range is cut into limbs of 11 bits in [-1024, 1023] under a top limb in [-top, top].
bits = lambda x: ceil(log2(x))
limbs = lambda b: 1 if b <= 20 else up(b + 1, 11)
top_limb = lambda b: 2 ** (b - 11 * (limbs(b) - 1))
lower = lambda b: sum(2 ** (11 * m + 10) for m in range(limbs(b) - 1))
proved = lambda b, top=None: (top or top_limb(b)) * 2 ** (11 * (limbs(b) - 1)) + lower(b)
weight = lambda b, top=None: (top or top_limb(b)) + 1024 * (limbs(b) - 1)


def rule(c):
    """All parameters of one run, from the counts of its circuit."""
    T, m, w = c.parties, (c.vectors + 3) * n, {}
    own = w["own"] = 10.5 * P * sqrt(m + 20 * sqrt(m) + 180)               # bound on the norm of an honest noise
    mask = w["mask"] = sqrt(5) * P * (sqrt(m) + 64)                        # step 3
    v = w["v"] = sqrt(1.76 * 256 * T * (mask**2 + own**2 / 2) / 27.4)      # step 3 passes up to 27.4 v^2
    w["open"] = sqrt(c.uses * n / 0.24) * (v + 2 * sqrt(T) * own)          # step 4, in units of 1/Q
    nu = w["nu"] = max(1 + sqrt(c.beside) / 2, sqrt(c.degree) / 2)
    w["d"] = 14 * nu * (v + own) * sqrt(187.1 * n / 0.05)                  # integers of claim (d)
    w["c"] = P / 2 * sqrt(300 * m)                                         # integers of claim (c)
    row = lambda x: 7.45 / sqrt(2) * 7.54 * sqrt(7 * c.squares) * (6.7 * x * x / P + sqrt(n))
    one = 10.5 * P * sqrt(n + 20 * sqrt(n) + 180)
    w["own row"], w["honest rows"] = row(one), row(sqrt(T) * one)
    reach = 10.5 * w["d"] + row(one)                                       # the noise and the party's own products
    w["d bits"] = bits(reach)
    w["d top"] = max(floor((reach + lower(w["d bits"])) / 2 ** (11 * (limbs(w["d bits"]) - 1))), 1)
    w["c bits"], w["e bits"], w["mask bits"] = bits(14.2 * w["c"]), bits(14.2 * 2 * sqrt(n / 2)), bits(14.2 * mask)
    w["bound d"] = 7.45 * sqrt(T) * w["d"] + row(sqrt(T) * one)
    w["bound c"] = P / 2 * sqrt(m) * v + P + P * T * proved(w["c bits"])
    norm = lambda b: sqrt(256 / 27.4) * T * proved(b)
    w["k"] = 2 * 2**17.8 * T / sqrt(0.095)
    w["f"] = sqrt(n / 2) * norm(w["e bits"]) / sqrt(0.053)
    w["k bits"], w["f bits"] = bits(14.2 * w["k"] + 400 * n), bits(14.2 * w["f"] * sqrt(n / 2)) + 1
    w["D"] = 2 ** max(bits((40 * T * sqrt(n) * norm(w["e bits"]) + norm(w["f bits"])) * 32 / 15), bits(256 * sqrt(T) * w["f"]))
    w["bound O"] = T * proved(w["k bits"]) + 400 * n * T * T
    star = w["bound d"] + T * proved(w["d bits"], w["d top"]) + (7 * 2**20 + 2) / 4
    need = max(14 * (v * v + P / 2) + 4 * P * star, 2 * (2 * w["bound c"] + 2 * P * T * proved(w["c bits"]) + P),
               16 * P * (8 * sqrt(T) * w["open"] + 4 * v * v / P), 2 * w["D"] * (2 * w["bound O"] + 1))
    last = prime_below(int(P * sqrt((10.5**2 - 1) / 1.64)), ())
    sent = max(ceil(max(log2(need) - log2(last), log2(2 * w["D"] * (w["bound O"] + 1))) + 0.02), 84)
    first = prime_below(2 ** (sent // 2), (last,))
    w["primes"] = (first, prime_below(2 ** (sent - sent // 2), (last, first)), last)
    w["rows"] = 23
    return w


def conditions(c, w):
    """Each condition as (name, value, bound), which holds if value <= bound. Widths are read as exact rationals."""
    T, m, (q0, q1, q2) = c.parties, (c.vectors + 3) * n, w["primes"]
    assert w["nu"] == 1.5 and proved(w["e bits"]) == 2**12 and 1.03 * sqrt(256 / 27.4) < 3.15 and 40 * sqrt(256 / 27.4) < 123
    Q, least = q0 * q1 * q2, min(w["primes"])
    v = Fr(w["v"]) * (1 + Fr(1, 2**45))
    root = lambda x: Fr(sqrt(x)) * (1 + Fr(1, 2**50))
    E_c, E_d = proved(w["c bits"]), proved(w["d bits"], w["d top"])
    yield "(a): cross terms of step 2 within 15 D/32", 123 * proved(w["e bits"]) * T * T * root(n) + 2 * T * proved(w["f bits"]), Fr(15 * w["D"], 32)
    yield "(a): B_O holds s^2 + k'", T * proved(w["k bits"]) + 400 * n * T * T, w["bound O"]
    yield "(a): step 2 does not wrap", 2 * w["D"] * (2 * Fr(w["bound O"]) + 1), Q
    yield "(b), (c): no wrap", 2 * (2 * Fr(w["bound c"]) + 2 * P * T * E_c + P), Q
    yield "(c): the bound holds the true sum", Fr(P, 2) * root(m) * v + P, Fr(w["bound c"])
    yield "(d): no wrap", 14 * (v * v + Fr(P, 2)) + P * (4 * (Fr(w["bound d"]) + T * E_d) + 7 * 2**20 + 2), Q
    yield "each prime reaches 2^41.9", Fr(2**41.9), least
    eta = Fr(up(2**45, least), 2**45)
    error = 4 * Fr(1, 2**128) + (eta + Fr(1, least) + Fr(1, 2 * P)) ** 3 * eta + (Fr(2**-43.5) + Fr(1, 2**46) + Fr(1, P)) ** 3
    yield "error of the check over its coins", error, Fr(2**-125.6)
    S = up(40 * n + n * weight(w["k bits"]) + 256 * (weight(w["mask bits"]) + 2 * weight(w["e bits"]) + weight(w["f bits"]))
           + 138 * weight(w["d bits"], w["d top"]) + 3 * weight(w["c bits"]), 2) + 2
    slack = 2**12 + 2**13 * (S // 2**13 + 1)
    yield "range of the slack", slack, Fr(2**24.8)
    yield "error of the rows modulo Q", (Fr(256 * (slack + S) + 2, P) + Fr(1, 2**41)) ** w["rows"], Fr(2**-233.6)
    yield "B_1 holds an honest noise", 10.5 * P * sqrt(m + 20 * sqrt(m) + 180), w["own"]
    others = v + Fr(w["own"])                              # norm of the noise of all parties but one
    parts = [Fr((sqrt(m) + 64) ** 2 / 2) / Fr(w["mask"] / P) ** 2, c.uses * n * others**2 / 2 / Fr(w["open"]) ** 2,
             Fr(187.1) * n * (196 * Fr(w["nu"]) ** 2 * others**2 + 1) / Fr(w["d"]) ** 2, Fr(3 * m, 4) / Fr(w["c"] / P) ** 2]
    yield "precision from openings, times P^2", parts[1], Fr(67, 1000)
    yield "precision on the noise, times P^2", sum(parts), Fr(28, 100)
    key = Fr(20 * (T - 1) / sin(pi / (2 * n)))             # largest value of the other keys at a root of X^n + 1
    under_k, under_f = 4 * key**2 / Fr(w["k"]) ** 2, (n * (Fr(315, 100) * 2**12 * T) ** 2 + 2 * key**2) / Fr(w["f"]) ** 2
    yield "precision under k", under_k, Fr(8, 100)
    yield "precision under f", under_f, Fr(12, 100)
    yield "precision on the keys", under_k + under_f, Fr(3, 4)
    yield "noise of an honest opening, in units of 1/P", (8 * root(T) * P * Fr(w["open"]) + 4 * v * v) / Q, Fr(1, 16)
    total = v + 2 * root(T) * Fr(w["own"])
    carried = (total**2 + T * Fr(w["own"]) ** 2) / 2 / Q + Fr(1195, 100) * T * P * Fr(w["open"]) / Q + T * Fr(2**-109.9)
    yield "noise under a carry, in units of 1/P", carried, Fr(1, 16)
    yield "honest sum of step 3", 1.76 * 256 * T * (w["mask"] ** 2 + w["own"] ** 2 / 2), 27.4 * w["v"] ** 2 * (1 + 2**-45)
    yield "honest sums of (d)", 7.45 * sqrt(T) * w["d"] + w["honest rows"], w["bound d"]
    yield "honest sums of (c)", P / 2 * sqrt(m) * w["v"] + P + P * T * E_c, w["bound c"] * (1 + 2**-45)
    yield "honest values in their ranges", max(
        (10.5 * w["d"] + w["own row"]) / E_d, 14.2 * w["c"] / E_c, 14.2 * w["mask"] / proved(w["mask bits"]), 28.4 * sqrt(n / 2) / 2**12,
        (14.2 * w["k"] + 400 * n) / proved(w["k bits"]), 28.4 * w["f"] * sqrt(n / 2) / proved(w["f bits"])), 1
    # At an exit the proof explains the coins of a noise, given the cell into which a rounded message puts it.
    yield "a step of the carry's bits spans 2^9 widths", 2**9 * Fr(w["open"]) * P * 2 ** carry_bits(T), Q


every = list(shapes())
distinct = sorted(set(every))
print(f"{len(every)} shapes, {len(distinct)} distinct counts, at most {max(c.vectors for c in every) + 3} vectors,"
      f" 2^{log2(sum(c.vectors + 4 for c in every)):.2f} ring elements in all")
worst, sizes, rings = {}, [], set()
for c in distinct:
    w = rule(c)
    rings.add(w["primes"])
    sizes.append((sum(map(log2, w["primes"])), log2(w["D"])))
    for name, value, bound in conditions(c, w):
        assert value <= bound, (name, c)
        room = lg(bound) - lg(value) + 0.0
        if name not in worst or room < worst[name][0]:
            worst[name] = (room, value, c)
print(f"{len(rings)} moduli, of {min(sizes)[0]:.1f} to {max(sizes)[0]:.1f} bits; D from 2^{min(s[1] for s in sizes):.0f} to 2^{max(s[1] for s in sizes):.0f};"
      f" last prime {max(rings)[2]} = {max(rings)[2] / P:.2f} P")
for name, (room, value, c) in worst.items():
    shown = f"{float(value):.4f}" if Fr(1, 1000) < value < 10 else f"2^{lg(value):.2f}"
    print(f"pass | {name} | least room {room:.3f} bit, at {shown}, {c.parties} parties, {c.vectors} vectors")

# The last tail: a quarter-net of 9^256 points, each off by 32 sqrt(m) + 1024 among m squares of fourth moment at most 3/4.
tail = lambda k, x: -(x - k - k * log(x / k)) / 2 / log(2)   # log2 of Chernoff's bound on a chi-square of k terms above x
print(f"tails: an honest noise above its bound 2^{max(tail(m, m + 20 * sqrt(m) + 180) for m in ((c.vectors + 3) * n for c in distinct)):.1f};"
      f" the 138 rows of (d) above 187.1 n at a root 2^{13 + tail(276, 4 * 187.1):.1f};"
      f" the rows of step 3 above (sqrt(m) + 64)^2/2 2^{1 + 256 * log2(9) - 1024 / 1.5 / log(2):.1f}")
squares = max(s for _, s, _ in noisy.values())
print(f"honest failures of a run: step 3 2^{tail(256, 1.76 * 256):.1f}, the 138 sums of (d) 2^{log2(138 * erfc(7.45 / sqrt(2))):.1f},"
      f" a zero among {squares} squares 2^{log2(squares / P):.1f}")

# The factor of game 4, for the first format, over Q_s/30 blocks at the worst counts for a block.
# The reduction draws the noise of a vector at the width s2 P around P times a normal x of width 1, on a coset of the last prime.
# The mass of that coset moves with x, and a view of precision 0.28 shows only a part of x.
last, s2 = max(rings)[2], sqrt(10.5**2 - 1)
ripple, turn, seen = 2 * exp(-2 * pi**2 * (s2 * P / last) ** 2), 2 * pi * P / last, 0.28 + 1 / 10.5**2
chi2 = ripple**2 * exp(-turn**2 * (1 - seen)) * (1 - exp(-2 * turn**2 * seen)) / 2
blocks = 97 * 2**58 / 30
vectors, opened = max((c.vectors + 3) / b for c, (_, _, b) in noisy.items()), max(o / b for o, _, b in noisy.values())
runs, mass = blocks + 2**47, sum(exp(-x * x / 8) for x in range(-60, 61))
hints = 256 * chi2 * n * vectors * blocks
samplers = ((256 * exp(2**-19) * 2**-95.1 + 2**-102.9) * n / 2 * opened + 2**-91.35 * n * vectors) * blocks + 2**-26 + 2**-12.437  # the premise on samplers
cut = runs * 2 * n * 2 * sum(exp(-x * x / 8) for x in range(21, 61)) / mass
ratios = cut + runs * 2**18 * 2**-84.3 + 2**-11  # pointwise: the cut, the same step for the keys, and all smaller ones
factor = (512 - 4 / 9) / 511 * 9 / 4 * samplers + 9 / 5 * (512 - 4 / 9) / 512 * hints + 512 / 511 * ratios  # Hoelder's inequality at p = 9/4
assert factor < 0.09
print(f"game 4: {vectors:.0f} vectors and {opened:.0f} openings a block; chi-square 2^{log2(chi2):.2f} a coefficient at the width {s2:.3f} P;"
      f" samplers {samplers:.4f}, hints {hints:.4f}, cut at 20 {cut:.4f}, other ratios {ratios - cut:.4f}; exponent {factor:.4f}")
print("log2 of Q, D, v and of the deviations: mask of step 3, noise of step 4 times Q, integers of (c) and (d), k, f")
for label, c in [("batch, 3 signers, 1 block", batch(3, 1, 11, 120, 72)), ("batch, 17 signers, 8 blocks", batch(17, 8, 11, 120, 60)),
                 ("batch, 128 signers, 8 blocks", batch(128, 8, 11, 60, 30)), ("key generation, 25 parties", Counts(25, 600, 40, 4, 1, 600))]:
    w = rule(c)
    print(f"  {label}: {c.vectors} vectors, {c.uses} uses;", f"{sum(map(log2, w['primes'])):.1f}",
          *(f"{log2(w[x]):.1f}" for x in ("D", "v", "mask", "open", "c", "d", "k", "f")))

c = batch(128, 8, 11, 60, 30)
plants = {
    "Q with one bit less": lambda w: w.update(primes=(w["primes"][0], prime_below(w["primes"][1] // 2, ()), w["primes"][2])),
    "half of D": lambda w: w.update(D=w["D"] // 2),
    "half the noise of step 4": lambda w: w.update(open=w["open"] / 2),
    "half the mask of step 3": lambda w: w.update(mask=w["mask"] / 2),
    "a quarter of f": lambda w: w.update(f=w["f"] / 4),
    "a range for (d) with one bit more": lambda w: w.update({"d top": 2 * w["d top"]}),
    "22 rows": lambda w: w.update(rows=22),
    **{f"half of {x}": lambda w, x=x: w.update({x: w[x] / 2}) for x in ("v", "own", "bound O", "bound c", "bound d")},
    **{f"one bit less in {x}": lambda w, x=x: w.update({x: w[x] - 1}) for x in ("k bits", "f bits", "mask bits", "c bits")},
    "half the range for (d)": lambda w: w.update({"d top": w["d top"] // 2}),
}
for name, change in plants.items():
    w = rule(c)
    change(w)
    failed = [x for x, value, bound in conditions(c, w) if value > bound]
    assert failed, name
    print(f"plant {name}: fails {'; '.join(failed)}")

iv.dps = mp.dps = 60


def ideal_sums(width):
    t, slack = iv.mpf(q) / (2 * iv.pi * width), 1 + iv.mpf(2) ** -1000
    whole, rest = [None] * 257, [None] * 257
    for j in range(256, -1, -1):
        b = mpf(((t * iv.sqrt(2 * iv.pi) * slack) ** (256 - j) * slack).b)
        r = b - 1 if j < 256 else mpf(2) ** -1000
        x = iv.mpf(q) ** (iv.mpf(j) / 256) / (16 * t * iv.sqrt(2 * iv.pi)) * (1 - iv.mpf(10) ** -40)
        if j < 256 and mpf(x.a) > 1 / mp.sqrt(2 * mp.pi):
            tail = mpf(((x * iv.sqrt(2 * iv.pi * iv.e) * iv.exp(-iv.pi * x * x)) ** 256).b)
            if tail < 1:
                y = tail / (1 - tail) * (1 + mpf(10) ** -40)
                b, r = min(b, 1 + y), min(r, y)
        if j < 256:
            b = min(b, q * whole[j + 1])
        whole[j], rest[j] = b, min(r, b)
    return whole, rest


def dual_sum(first, second):
    (t1, _), (t2, r2) = ideal_sums(first), ideal_sums(second)
    return float(mp.log(sum(comb(256, d) * min(t2[256 - d] ** 6, 6 * r2[256 - d] * t2[256 - d] ** 5)
                            * (t1[256 - d] / mpf(q) ** d) ** 5 for d in range(1, 257)) * (1 + mpf(10) ** -30), 2))


print("one dither: deviations, the part that smooths, and log2 of the mean dual sum (at most -440 is needed)")
variance = 472433829120
for T_c, g, F in [(8, (3, 20), (28290, 9220)), (32, (4, 20), (64610, 10230)), (64, (4, 24), (76440, 14670)), (128, (5, 30), (101400, 18780))]:
    rest = [floor(sqrt(Fr(f * f, T_c) - Fr(variance, 640 * x * x))) for f, x in zip(F, g)]
    d = dual_sum(*rest)
    assert d <= -440
    print(f"  T_c = {T_c}: {F[0] / sqrt(T_c):.0f}, {F[1] / sqrt(T_c):.0f}; {rest[0]}, {rest[1]}; {d:.0f}")
narrow = dual_sum(7127, 1300)
assert narrow > -440
print(f"control: widths (7127, 1300) give only {narrow:.0f}")


# Exits on a range, for one honest party. Keys are cut at 20 and the range of the slack covers all values, so neither ends a run.
def beyond(x):
    """log2 of a bound on the chance that a normal value lies x deviations or more from its mean."""
    return 1 - x * x / 2 / log(2) - log2(x * sqrt(2 * pi))


def far(x):
    """The same for a sum of discrete Gaussians, by Chernoff's bound."""
    return 1 - x * x / 2 / log(2)


def chaos(x, frobenius, norm):
    """log2 of Chernoff's bound on |g^T M g| > x for a normal g and a matrix M whose eigenvalues come in pairs of opposite sign."""
    return 1 + min(-u * x / (2 * norm) + (u * frobenius / (2 * norm)) ** 2 / (1 - u * u) for u in (i / 100 for i in range(1, 51))) / log(2)


def exits(c, w):
    """log2 of the count times the tail, for each kind of value that a party tests against a range. A row may have any weight up to n."""
    shares = sqrt(w["f"] ** 2 * n + 2 * (2 * 20 * n * sqrt(n)) ** 2)      # f less s e' and u e under a row, with |s|_1 and |u|_1 up to 20 n
    # A row on the weighted own products is a quadratic form in the noise. At a root of X^n + 1 a weight is at most 7, the row at most n
    # (its squares sum to at most n^2 over the roots), and the matrix that counts products has norm at most 2 nu.
    room = (proved(w["d bits"], w["d top"]) - 10.5 * w["d"] - 7 * n * 2**20) * P / (10.5 * P) ** 2   # residues of own products move a row by less than 7 n 2^20
    coset = c.vectors * n * log2(1 + 2.01 * exp(-2 * pi**2 * (10.5 * P / w["primes"][2]) ** 2 / 1.5))   # Chernoff's step narrows a variance by 1.5 at most
    return {"k'": log2(n) + beyond((proved(w["k bits"]) - 400 * n) / w["k"]), "mask": 8 + beyond(proved(w["mask bits"]) / w["mask"]),
            "(c)": log2(3) + beyond(proved(w["c bits"]) / w["c"]), "images of e": 9 + far(proved(w["e bits"]) / (2 * sqrt(n))),
            "images of f'": 8 + far(proved(w["f bits"]) / shares), "(d)": log2(138) + coset + chaos(room, 7 * w["nu"] * n * sqrt(c.vectors), 7 * w["nu"] * n)}


add = lambda xs: log2(sum(2.0**x for x in xs))
found = [(exits(c, rule(c)), tail(m, m + 20 * sqrt(m) + 180), c) for c in distinct for m in [(c.vectors + 3) * n]]
print("exits on a range, log2 of the chance for one party, the largest over all shapes:", ", ".join(f"{k} {max(e[k] for e, _, _ in found):.1f}" for k in found[0][0]))
total, c = max((add([*e.values(), b + 1]), c) for e, b, c in found)
print(f"with the bound B_1 on a noise and on the noise that replaces it: 2^{total:.1f} a run, at {c.parties} parties and {c.vectors} vectors")
every_party = max(add([*e.values(), b + 1]) + log2(c.parties) for e, b, c in found)
rows = add([13 + tail(276, 4 * 187.1), 1 + 256 * log2(9) - 1024 / 1.5 / log(2)])
print(f"beside the two bounds on rows, 2^{add([total, rows]):.1f}, or 2^{add([every_party, rows]):.1f} if all parties of a run count")
assert total < -135 and add([every_party, rows]) < -127
for name in ("one bit less in k bits", "half the range for (d)"):
    w = rule(c)
    plants[name](w)
    print(f"plant {name}: 2^{min(0.0, add(exits(c, w).values())):.1f}")
    assert add(exits(c, w).values()) > -127


def spectrum(sign, d=32):
    """The eigenvalues of a row on the weighted products v0 v0, v0 v1 and v1 v2 modulo X^d - sign, and the bound 7 nu d on them."""
    rng, shift, M = np.random.default_rng(1), np.roll(np.eye(d), 1, 0), np.zeros((3 * d, 3 * d))
    shift[0, d - 1] = sign
    powers, row = [np.linalg.matrix_power(shift, k) for k in range(d)], rng.choice([-1, 0, 0, 1], d)
    for x, y in ((0, 0), (0, 1), (1, 2)):
        seen = sum(rng.choice([-1, 1]) * powers[rng.integers(d)] for _ in range(7)).T @ row
        form = np.array([p.T @ seen for p in powers]) / 2                 # entry (i, j) is half the row on X^i X^j
        M[x * d:(x + 1) * d, y * d:(y + 1) * d] += form
        M[y * d:(y + 1) * d, x * d:(x + 1) * d] += form.T
    return np.linalg.eigvalsh(M), 7 * np.linalg.norm([[2, 1, 0], [1, 0, 1], [0, 1, 0]], 2) / 2 * d


(values, bound), (cyclic, _) = spectrum(-1), spectrum(1)
paired = lambda x: bool(np.allclose(x, -x[::-1]))
print(f"check at degree 32: eigenvalues in pairs {paired(values)}, largest {values.max():.0f} under {bound:.0f},"
      f" root of the sum of squares {np.linalg.norm(values):.0f} under {bound * sqrt(3):.0f}; control, modulo X^32 - 1: in pairs {paired(cyclic)}")
assert paired(values) and values.max() <= bound and np.linalg.norm(values) <= bound * sqrt(3) and not paired(cyclic)
