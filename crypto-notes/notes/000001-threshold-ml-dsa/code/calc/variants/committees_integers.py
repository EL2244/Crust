"""The integer program of proofs/glaze-committees-integers.md: its constants, the bounds of Lemma 1 at the ends of its region, the rows, and runs on words of 128 bits.

Run: python3 committees_integers.py   (under a minute)
The rows are those of committees_costs.out and, above five holders, of ogive_costs.out. Each check has a control that fails.
"""
import random
import re
import sys
from hashlib import sha3_256
from math import isqrt
from pathlib import Path

from mpmath import floor, log, mp, mpf, sqrt

mp.prec = 400
HERE, ok = Path(__file__).resolve().parent, []
RL = 245461841629398282873184673143046618760
RS = 177063290163490348481642059157802705261
KAP = {3: 15399092747990707263439768495925312656, 4: 7532793738471517003159606440586690994, 5: 3725606786421232672720458990732053503}
LN2, V0, VAR = log(2), 1183**2, 2**31 * (1 + 2**28 + 2**56 + 2**84)
UNIT = LN2 / 2**65
D2 = VAR * UNIT**2      # the square of the deviation of the first pad value
lg = lambda x: float(log(x, 2))


def check(name, holds, control):
    ok.append(bool(holds) and not control)
    print("ok  " if ok[-1] else "FAIL", name, flush=True)


# The program. A value that leaves its word raises an error.
def word(x, signed=False):
    if not (-2**127 <= x < 2**127 if signed else 0 <= x < 2**128):
        raise OverflowError
    return x


def mul(a, b): return word(word(2 * (a >> 64) * (b >> 64)) + (word((a >> 64) * (b % 2**64)) >> 63) + (word((a % 2**64) * (b >> 64)) >> 63))


def root(x):
    """The largest integer whose square is at most x, in 64 steps that do not branch on x."""
    r = 0
    for step in range(64):
        bit = 1 << 126 - 2 * step
        take = ~(x - r - bit >> 128)      # all ones if x >= r + bit, else zero
        x, r = x - (word(r + bit) & take), (r >> 1) + (bit & take)
    return r


def constants(r, scale=116):
    return (word((RL >> 2) // (6 * 10**8) * (2 * 10**5 * r["level"] + 3 * r["bnd"]**2), True) >> 60, (RL >> 14) // (96 * r["v"]), 288 * r["v"] * r["bnd"]**2,
            (RS >> 118 - scale) // (225 * 10**6 * r["v"]))


def total(r, P, S, second, k, scale=116, terms=20, shift=lambda x, n: x >> n):
    c0, k1, m0, k2 = constants(r, scale)
    T = root(word(word((m0 - 10**8 * S) * k2) - 2**scale))
    z, p = mul(k << 63, KAP[r["g"]]), RL // terms
    for m in range(terms - 1, 0, -1):
        p = word(RL // m - mul(p, z))
    return word(c0 + (word(P * k1, True) >> 48) - shift(word(T * second, True), scale // 2) + (mul(p, z) >> 62), True)


def exact(r, P, S, second, k):
    B2, nu2 = mpf(r["bnd"])**2 / 10**8, mpf(S) / (288 * r["v"])
    return (mpf(r["level"]) / 3000 + B2 / 2 + mpf(P) / (96 * r["v"])) / UNIT - sqrt((B2 - nu2) / D2 - 1) * second + 2**65 * log(1 + mpf(k) / 2**64 * (mpf(2)**(mpf(1) / 2**r["g"]) - 1), 2)


reach = lambda v: isqrt(144 * v) + 7 * 2**next(j for j in range(99) if v <= 496 * 4**j)      # a bound on the size of a value of Sample
PAD = reach(2**31) * (1 + 2**14 + 2**28 + 2**42)
most_s = lambda r: 288 * r["bnd"]**2 * (r["v"] - V0) // 10**8
most_p = lambda r: 32 * isqrt(2816 * 32 * r["v"] * most_s(r)) + 32
reserve = lambda r: V0 * mpf(r["bnd"])**2 / (10**8 * r["v"] * D2)
inside = lambda r: r["g"] in KAP and 9 * 10**7 <= r["v"] <= 26 * 10**7 and r["bnd"] <= 1400 and 0 <= r["level"] <= 2600 and reserve(r) >= 2.2


corners = lambda r: [(P, S, g, k) for P in (-most_p(r), 0, most_p(r)) for S in (0, most_s(r)) for g in (-PAD, PAD) for k in (0, 2**64 - 1)]


def digest(r, last=lambda x, n: x >> n, **how):
    ends = [total(r, *x, **how) for x in corners(r)]
    values = ends + [total(r, 0, j * most_s(r) // 8, PAD, 0, **how) for j in range(9)] + [last(x - first, 65 - r["g"]) for x in ends for first in (-PAD, PAD)]
    return sha3_256("\n".join(map(str, values)).encode()).hexdigest()[:16]


inner = lambda r, **how: total(r, -2**39, 2**26, 2**60 + 1, 2**63 + 1, **how)


def inputs(r, rng, count):
    return corners(r) + [(rng.randint(-most_p(r), most_p(r)) >> rng.randrange(12), rng.randint(0, most_s(r)), rng.randint(-PAD, PAD), rng.getrandbits(64)) for _ in range(count)]


def rows():
    read = lambda name, form: re.findall(form, (HERE / name).read_text(), re.M)
    row = lambda name, g, v, b, level: dict(name=name, g=g, v=int(v) * 10**5, bnd=round(float(b) * 10**4), level=round(float(level) * 10**3))
    first = [row(f"committees, {p} {n}", 5, v, b, x) for p, n, v, b, x in read("committees_costs.out", r"^(stock|Gaussian), (\d+) \| \d+ \| (\d+) \| ([\d.]+) \| [\d.]+ \| ([\d.]+) \|")]
    chain = [row(f"Ogive, {p} {n}", int(s).bit_length() - 1, v, b, x) for p, n, s, v, b, x in
             read("ogive_costs.out", r"^(stock|Gaussian), (\d+) \| (\d+), \d+, \d \| \d+ \| (\d+) \| ([\d.]+) \| ([\d.]+) \| -\d+ to \d+ \| [\d.]+ \| [\d.]+ \| \d+, ")[:12] if int(n) > 5]
    return first, chain


print("1. Constants")
true = lambda d: [int(floor(x)) + d for x in (2**127 / LN2, mpf(2)**(126 + 115) / (LN2**2 * VAR), *(2**127 * (mpf(2)**(mpf(1) / 2**g) - 1) for g in KAP))]
check("RL, RS and KAP at g = 3, 4, 5 are their reals, rounded down", [RL, RS, *KAP.values()] == true(0), [RL, RS, *KAP.values()] == true(1))
rng = random.Random(1)
squares = [x * x + d for x in (2**58, 2**64 - 1, rng.getrandbits(63)) for d in (-1, 0, 1)] + [rng.getrandbits(128) for _ in range(2000)]
check("the root in 64 steps is the integer root", all(root(x) == isqrt(x) for x in squares), root(2**126 - 1) == 2**63)

print("\n2. The bounds of Lemma 1, at the ends of the region")
V, low, B, bnd, level = 26 * 10**7, 9 * 10**7, mpf("0.14"), 1400, 2600
M0, span = 288 * V * bnd**2, 32 * sqrt(2816 * 32 * 288)      # each partial sum of P is at most span V B
under = lambda name, x, bits: check(f"{name} is 2^{lg(x):.3f}, under 2^{bits}", x < mpf(2)**bits, x < mpf(2)**(bits - 0.5))
under("a pad value", PAD, 61.17)
under("M0", M0, 57.03)
under("S", mpf(M0) / 10**8, 30.5)
under("a coefficient of X", sqrt(mpf(M0) / (49 * 10**8)), 12.5)
under("P", span * V * B, 42.5)
under("K1", 2**113 / (LN2 * 96 * low), 80.6)
under("P K1", span * B * 2**113 / (LN2 * 96), 121.5)
under("M K2", 2**116 * B**2 / D2, 126.4)
under("T g''", 2**58 * B / sqrt(D2) * mpf(2)**61.17, 124.4)
under("the factor of C0", 2 * 10**5 * level + 3 * bnd**2, 29)
under("the product in C0", mpf(RL) / (24 * 10**8) * 2**29, 125.4)
under("x' - g'", (mpf(level) / 3000 + B**2 / 2 + span * B / 96) / UNIT + (B / sqrt(D2) + 1) * mpf(2)**61.17 + 2**62 + 15, 73.5)
under("49 10^8 a_0 before the key check, for coefficients of X up to 88 * 25", 49 * 10**8 * (1280 + 32 * 1536) * (isqrt(144 * 13994 // 256) * 25)**2, 70.1)
under("the right side of the key check", 5000 * 10**16 * 127 * (mpf(M0) / (49 * 10**8))**2, 122.2)
lack = 1.01 * mpf(M0)
check("the argument of the root stays over 2^116", 1.2 * mpf(2)**116 - lack > 2**116, 1.0 * mpf(2)**116 - lack > 2**116)
pad, rest = (lack / 2**59 + 1) * mpf(2)**(61.17 - 58), mpf(2)**-30 + mpf(2)**-4.5 + mpf(2)**-57 + mpf(2)**-11
check(f"the root is low by under 1.26 and the pad term moves by {float(pad):.2f}, under 11.4", lack / 2**59 < 0.26 and pad < 11.4, pad < 9)
check(f"x' is low by under {float(3 + rest + 11.4):.2f} and high by under {float(1 + rest + 11.4):.2f}, both under 15", 3 + rest + 11.4 < 15, 3 + rest + 11.4 < 14)
z = mpf(2)**0.125 - 1
check("z is under 0.0906, and the rest of the series under 2^-11", z < 0.0906 and 2**65 * z**21 / (21 * LN2) < mpf(2)**-11, 2**65 * z**11 / (11 * LN2) < 2**7)
check("a value of Sample lies within 13 deviations at each V and 32 V, in steps of 10^5", all(reach(x)**2 < 169 * x for v in range(900, 2601) for x in (v * 10**5, 32 * v * 10**5)), reach(V)**2 < 144 * V)
gap = 15 + B / sqrt(D2) / 2 + 2 * z / LN2 + 0.5
small = (3 * 2**70 + 1) * (2824 * mpf(2)**-92.43 + mpf(2)**-118.1 + mpf(2)**-137 + mpf(2)**-90.7 + mpf(2)**-90) + 6 * 2**70 * 640 * mpf(2)**-105.1
check(f"x' + 1/2 lies within {float(gap):.1f} of the ideal value, 35 units cost under 2^-90.7, and Lambda_s for Ogive is {float(small):.5f}, under 0.0016",
      gap < 35 and 2**15 * 35**2 / (2 * mpf(VAR)) < mpf(2)**-90.7 and small < 0.0016, 2**15 * 35**2 / (2 * mpf(VAR)) < mpf(2)**-92)

print("\n3. Rows: g, V/10^5, bnd, level | zeta B^2 / D2^2 | errors seen on 24 corners and 200 random inputs | P*, S* | digest | Total(-2^39, 2^26, 2^60 + 1, 2^63 + 1)")
print(f"The corners take P in (-P*, 0, P*), S in (0, S*), g2 in (-{PAD}, {PAD}) and k in (0, 2^64 - 1), with k changing fastest.")
print("The digest is the first 8 bytes of SHA3-256 over 81 integers in decimal, with a newline between them: Total at the 24 corners, Total(0, j S* // 8, g2, 0) for j = 0 to 8")
print("at the positive g2, and the counts at each corner for the first pad value at the negative and then the positive g2.")
first, chain = rows()
seen = []
for r in first + chain:
    e = [total(r, *x) - exact(r, *x) for x in inputs(r, rng, 200)]
    seen += e
    print(f"{r['name']}: {r['g']}, {r['v'] // 10**5}, {r['bnd']}, {r['level']} | {float(reserve(r)):.2f} | {float(min(e)):.1f} to {float(max(e)):.1f} | {most_p(r)}, {most_s(r)} | {digest(r)} | {inner(r)}")
check(f"all {len(first)} and {len(chain)} rows lie in the region", (len(first), len(chain)) == (14, 6) and all(map(inside, first + chain)), inside(dict(first[7], bnd=540)))
ends = [dict(g=g, v=v, bnd=b, level=x) for g in KAP for v in (low, V) for b in (next(b for b in range(1400) if reserve(dict(v=v, bnd=b)) >= 2.2), bnd) for x in (0, level)]
seen += [total(r, *x) - exact(r, *x) for r in ends for x in inputs(r, rng, 50)]
check(f"on these rows and on the {len(ends)} corners of the region no word overflows and each error lies under 15 (seen: {float(min(seen)):.2f} to {float(max(seen)):.2f}), and not with eight terms of the series",
      max(map(abs, seen)) < 15, max(abs(total(first[0], *x, terms=8) - exact(first[0], *x)) for x in inputs(first[0], rng, 0)) < 2**7)
toward_zero = lambda x, n: x >> n if x >= 0 else -(-x >> n)
check("14 terms of the series miss each digest at g = 3, and a shift of T g2 toward zero misses each digest, while both meet all values of the last column",
      all(digest(r, terms=14) != digest(r) for r in chain) and all(digest(r, shift=toward_zero) != digest(r) for r in first + chain),
      any(inner(r, terms=14) != inner(r) for r in chain) or any(inner(r, shift=toward_zero) != inner(r) for r in first + chain))


def fits(r, scale):
    try:
        return total(r, 0, 0, 0, 0, scale) is not None
    except OverflowError:
        return False


check("a count that rounds toward zero misses each digest, and so does the root at the scale 2^118 wherever it fits",
      all(digest(r, last=toward_zero) != digest(r) and (not fits(r, 118) or digest(r, scale=118) != digest(r)) for r in first + chain), digest(first[0], scale=116) != digest(first[0]))
check("with the root at the scale 2^118 the word overflows on these rows alone: " + "; ".join(r["name"] for r in first + chain if not fits(r, 118)), not fits(first[6], 118), not fits(first[6], 116))
sys.exit(not all(ok))
