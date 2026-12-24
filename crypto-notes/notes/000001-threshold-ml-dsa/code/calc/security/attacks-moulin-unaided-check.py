"""Unaided Moulin's final check, scaled down: whole weights in place of digits, and a small prime in the modulus (ideas/test-hidden/preprocessing-engine.md).

Run: python3 attacks-moulin-unaided-check.py   (about three minutes)

Both parts follow section 6 of specs/moulin-unaided-engine.md on small rings. Ideal: the proof on the uploads, so each claim holds modulo Q on the true phases and masks.

Part 1, opening claims (E7). One pair of phases over Z[Z]/(Z^n + 1) gives n products modulo P. They stand for hidden slots of two ciphertexts that meet no other pair, which later openings read.
The layouts have such pairs from 16 attempts on. A lane draws a weight for each product, after all are fixed.
The honest party adds phases of deviation 8P and a mask of half-width Q/512. With digits (base 5 here) each sum is tested against 0.3 Q.
Whole weights drop this bound and the own test E3 too, since honest values exceed them. At 128 parties most honest runs would fail even so.
The move: a cheater adds d to the constant term of both phases, with d^2 near Q/D, and all products are moved by -Q/D modulo P.
If D divides the constant term w of the weight polynomial, the sum wraps Q just w/D times, and the wraps make up for the false values.
Products of d with honest phases blur the count of wraps by a normal term of deviation s, so a lane passes with chance erf(1/(2 sqrt(2) s))/D. A blind guess passes with 1/P.
The last lines of this part are computed from the constants of the specification, for one honest party, 167 ciphertexts and the best d, with the chance that E2 on sums passes.

Part 2, linking claims (E6). A list of 64 short entries gets a multiple of Q/p in one entry, and the cheater sends the projection of the short list. Four claims weigh the 256 rows, uniformly modulo Q.
No field of an engine is modelled, so the part does not show which field can carry such a shift, or what a pass would show.
"""
import math
import random
import sys

import numpy as np

bad = []


def line(kind, text, hits, trials, want):
    ok = abs(hits - trials * want) <= 4 * math.sqrt(trials * want) + 1
    print(f"{kind:7} | {text} | {hits} of {trials}; by the count {trials * want:.1f}" + ("" if ok else " | UNEXPECTED"), flush=True)
    bad.extend([] if ok else [text])


centre = lambda x, m: (x + m // 2) % m - m // 2

# ---- Part 1

BASE, DIGITS = 5, 6


def ring(size, prime):
    global n, P, SLOT, BACK
    n, P = size, prime
    root = next(r for r in (pow(g, (P - 1) // (2 * n), P) for g in range(2, 99)) if pow(r, n, P) == P - 1)
    SLOT = [[pow(root, (2 * i + 1) * k, P) for k in range(n)] for i in range(n)]
    BACK = [[pow(root, -(2 * i + 1) * k, P) for i in range(n)] for k in range(n)]


def times(a, b):
    out = [0] * (2 * n)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return [out[k] - out[k + n] for k in range(n)]


const = lambda a, b: a[0] * b[0] - sum(a[k] * b[n - k] for k in range(1, n))


def digits(w):
    out = []
    for _ in range(DIGITS):
        out.append([centre(x, BASE) for x in w])
        w = [(x - r) // BASE for x, r in zip(w, out[-1])]
    assert not any(w)
    return out


def lane(product, opened, Q, whole, rng):
    """True if the lane passes."""
    weights = [rng.randrange(P) for _ in range(n)]
    w = [centre(sum(x * y for x, y in zip(weights, row)), P) for row in BACK]
    parts = [w] if whole else digits(w)
    masks = [rng.randrange(-Q // 512, Q // 512) for _ in parts]
    masks[0] -= centre(sum(BASE ** k * x for k, x in enumerate(masks)), P)
    sums = [centre(const(part, product) + mask, Q) for part, mask in zip(parts, masks)]
    return (whole or all(abs(x) <= 3 * Q // 10 for x in sums)) and (sum(BASE ** k * x for k, x in enumerate(sums)) - sum(x * y for x, y in zip(weights, opened))) % P == 0


def run(Q, D, whole, lanes, trials, lie=True):
    rng, hits, d = random.Random(f"{Q} {D} {whole} {lanes} {lie}"), 0, math.isqrt(Q // D)
    for _ in range(trials):
        a, b = ([round(rng.gauss(0, 8 * P)) + d * (k == 0) for k in range(n)] for _ in range(2))
        product = times(a, b)
        opened = [(sum(x * y for x, y in zip(product, row)) - lie * Q * pow(D, -1, P)) % P for row in SLOT]
        hits += all(lane(product, opened, Q, whole, rng) for _ in range(lanes))
    return hits


def chance(Q, D, n, P, deviation, bound=0.5):
    s = math.sqrt(2 * n / 12) * P * math.sqrt(Q / D) * deviation / Q
    return math.erf(bound / (math.sqrt(2) * s)) / D


print("Part 1: false products that pass")
for size, prime, Q, D, lanes, trials in ((16, 7681, 2 ** 80 - 65, 16, 1, 8000), (16, 7681, 2 ** 80 - 65, 64, 1, 8000), (16, 7681, 2 ** 80 - 65, 16, 2, 30000), (16, 7681, 2 ** 54 - 33, 16, 1, 8000),
                                         (16, 7681, 2 ** 54 - 33, 64, 1, 16000), (16, 7681, 2 ** 56 - 5, 8, 2, 30000), (32, 12289, 2 ** 58 - 27, 16, 1, 12000), (64, 7681, 2 ** 56 - 5, 16, 1, 4000)):
    ring(size, prime)
    line("event", f"whole weights, n = {n}, P = {P}, Q of {Q.bit_length()} bits, D = {D}, lanes {lanes}", run(Q, D, True, lanes, trials), trials, chance(Q, D, n, P, 8 * P) ** lanes)
ring(16, 7681)
for Q, lanes in ((2 ** 80 - 65, 1), (2 ** 80 - 65, 2), (2 ** 54 - 33, 1)):
    line("control", f"digits, n = {n}, P = {P}, Q of {Q.bit_length()} bits, D = 16, lanes {lanes}", run(Q, 16, False, lanes, 30000), 30000, P ** -lanes)
line("honest", "digits, the same long phases and true products", run(2 ** 80 - 65, 16, False, 2, 500, False), 500, 1)

p0, p1, p2, p3 = 2 ** 50 - 591, 2 ** 34 - 143, 2 ** 34 - 207, 2 ** 46 - 1103
Q1, P1, PB1, BL, chain = p0 * p1 * p2 * p3, 240 * 8380417 * 2 ** 13 + 1, 17 * 2 ** 127, 19 * 2 ** 151, [1, 6]
while len(chain) < 21:
    chain.append(7 * chain[-1] - chain[-2])
phase = math.sqrt(p0 ** 2 / 12 + (7.66 * P1) ** 2)
row = math.sqrt(13.2 ** 2 * (sum(a * a for a in chain) + 16 * chain[-1] ** 2) + 167 * 16384 * phase ** 2 / 2)      # the honest part of one row of the projection
rng = np.random.default_rng(1)
both, noise = rng.choice([-1, 0, 0, 1], (2, 20000, 256)).sum(0), rng.normal(0, row, (20000, 256))
for size in (3, 17, 128):
    best = []
    for bound in (0.5, size * BL / Q1):
        tries = [(d2, (((both * math.sqrt(d2) + noise) ** 2).sum(1) <= size ** 2 * PB1).mean()) for d2 in np.arange(0.6, 1.1, 0.05) * size ** 2 * PB1 / 256]
        best.append(max(math.log2(e2) + 3 * math.log2(chance(Q1, Q1 / d2, 16384, P1, phase, bound)) for d2, e2 in tries if e2))
    print(f"computed at full size, {size} parties, three lanes: whole weights pass with 2^{best[0]:.0f}, or 2^{best[1]:.0f} if the bound of E7 stays; digits with 2^{-3 * math.log2(P1):.1f}")


# ---- Part 2

def linked(primes, p, trials):
    """The primes stay under 2^31, and each value is kept as its residues."""
    rng, hits, Q = np.random.default_rng(p), 0, math.prod(primes)
    for _ in range(trials):
        short, mask = rng.integers(-9, 10, 64), rng.integers(-99, 100, 256)
        rows = rng.integers(0, 2, (256, 64)) * rng.choice([-1, 1], (256, 64))
        sent, ok = mask + rows @ short, True
        for m in primes:
            true = short.copy()
            true[0] += Q // p % m
            weights = rng.integers(0, m, (4, 256))
            ok &= not (weights @ ((mask + rows @ true - sent) % m) % m).any()
        hits += ok
    return hits


print("Part 2: a long entry that passes four linking claims")
LARGE = [65537, 65521]
for p, trials in ((3, 4000), (5, 20000), (7, 40000)):
    line("event", f"the modulus holds the prime {p}", linked([p] + LARGE, p, trials), trials, p ** -4)
line("control", "all primes have 16 bits or more", linked(LARGE, LARGE[1], 20000), 20000, LARGE[1] ** -4)
print(f"rule: p^-4 a run, so 2^-104 at 26 bits, or 2^-40 over 2^64 runs, and 2^{-4 * math.log2(p2):.1f} at the smallest prime of the engine")
sys.exit(1 if bad else 0)
