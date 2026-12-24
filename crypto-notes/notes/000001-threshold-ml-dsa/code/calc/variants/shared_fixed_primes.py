"""How often three squares by a search for primes fail, for the first two rows of Table 1 of proofs/pingo-fixed.md.

Run: python3 shared_fixed_primes.py   (under a minute)

The search takes n = 4x + 1, tries the 16,384 even y nearest the root, and succeeds if n is a square or some n - y^2 is 1
or a prime. The values are those of the relation of section 2, with a rank of 36 or 32 bits and the gap's two ends as
4 (Theta -+ eta) + 1. Parts 1 and 2 are exhaustive. Part 3 is a heuristic: n - y^2 is prime with chance 2 S / ln(n - y^2),
apart for each y, where S is the product of 1 - chi / (p - 1) over the odd primes p below 10,000, for the Legendre symbol chi
of n. It averages over the residues that n takes in its range, at the largest n of each shell. Part 4 checks the density
on numbers that are squares modulo 3 to 23, with a control that leaves S out. code/glaze/shared/examples/prime_squares.rs
runs and times the search.
"""
import json
import random
from math import log, log2
from pathlib import Path

from numba import njit
from sympy import isprime, primerange

from _shared_fixed import HIGH, LAM, TAILS, UNIT, isqrt, np

TRIES, TOP, STEP, PRIMES = 16384, 2**28, 1e-4, list(primerange(3, 10000))
B = max(row[0] for row in json.loads((Path(__file__).absolute().parent / "_pingo_rows.json").read_text()).values())


@njit
def sieve(top):
    """At place k: whether 4k + 1 is 1 or a prime."""
    odd = np.ones(top // 2, np.uint8)
    for i in range(1, int(top**0.5) // 2 + 1):
        if odd[i]:
            odd[2 * i * (i + 1)::2 * i + 1] = 0
    return odd[::2].copy()


@njit(boundscheck=True)
def tries(good, n, root):
    """The number of the first try that serves, or 0."""
    if root * root == n:
        return 1
    for i in range(min(TRIES, root // 2 + 1)):
        y = root - root % 2 - 2 * i
        if good[(n - y * y) // 4]:  # past the table this raises an error
            return i + 1
    return 0


@njit
def scan(good, top):
    missed, most, root = [0], 0, 1
    for n in range(1, top, 4):
        while (root + 1)**2 <= n:
            root += 1
        k = tries(good, n, root)
        most = max(most, k)
        if k == 0:
            missed.append(n)
    return missed[1:], most


good = sieve(TOP)
missed, most = scan(good, 2**30)
print(f"1. Of all n = 1 mod 4 below 2^30 the search misses {len(missed)}, and the others take at most {most} tries: {list(missed)}")
radii = [4 * x * (h - x) + 1 for low, h in zip([2**15 + 1] + HIGH, HIGH) for x in range(low - 1, h + 1)]
print(f"2. (R4): it misses {sum(tries(good, n, isqrt(n)) == 0 for n in radii)} of the {len(radii):,} values")
for bits in (36, 32):
    start = [int(2**bits * p) for p in TAILS]
    short = [4 * r * (k - 1 - r) + 1 for k, low in zip(start, start[1:]) for r in {*range(low, min(k, low + 2**14)), *range(max(low, k - 2**14), k)}]
    print(f"   (R3), rank of {bits} bits: it misses {sum(n in missed for n in short)} of the {sum(n < 2**30 for n in short):,} ranks with n below 2^30")
pad = int(B * UNIT)
print(f"   (R5) and (R6): a value is about uniform up to twice the pad, which is under {pad:,} on the rows, so each range meets a missed value with chance 2^{log2(len(missed) / (2 * pad + 1)):.1f} or more")
spread = 2 * 2**13 / 6**0.5  # the deviation of the squared norm under the random rounding of a
print(f"   (R1): the largest missed value lies {((2**13 + 8)**2 - 2**26 - 257 / 6 - max(missed) // 4) / spread:.0f} deviations from the mean")


def law(chi):
    """The masses of ln S on a grid, from the chances of chi = 1 and chi = -1 at each prime."""
    size, zero = round(6 / STEP), round(3.5 / STEP)
    w = np.zeros(size)
    w[zero] = 1
    for p in PRIMES:
        (down, up), a, b = chi(p), round(-log(1 - 1 / (p - 1)) / STEP), round(log(1 + 1 / (p - 1)) / STEP)
        x = (1 - down - up) * w
        x[:-a] += down * w[a:]
        x[b:] += up * w[:-b]
        w = x
    keep = np.flatnonzero(w.reshape(-1, 20).sum(1))
    return w.reshape(-1, 20).sum(1)[keep], np.exp((20 * keep - zero) * STEP)  # each cell at its least S


def fails(masses, n, count):
    root = isqrt(n) & ~1
    rate = 2 / np.log([float((root + 1)**2 - (root - 2 * i)**2) for i in range(min(count, root // 2))])
    return np.logaddexp2.reduce([log2(m) + np.log2(1 - np.minimum(s * rate, 0.999)).sum() for m, s in zip(*masses)])


def of_rank(k):
    def chi(p):
        r, square = np.arange(p), np.zeros(p, bool)
        square[r * r % p] = True
        n = (4 * r * ((k - r) % p) + 1) % p
        return (square[n] & (n > 0)).mean(), (~square[n]).mean()
    return law(chi)


print("3. Range | largest n | log2 of the chance of a miss at 4,096 and 16,384 tries")
theta = int(2.0**63 * (1 + (0.0226 * B + 1e-5) / float(LAM)))
even = law(lambda p: ((p - 1) / (2 * p),) * 2)
gap = [1 + fails(even, 8 * theta, c) for c in (4096, TRIES)]
print(f"   both ends of the gap | 2^{log2(8 * theta):.1f} | {gap[0]:.1f}, {gap[1]:.1f}")
for bits in (36, 32):
    start, out = [int(2**bits * p) for p in TAILS], []
    for k, low in zip(start, start[1:]):
        r = max(low, (k - 1) // 2)
        if 4 * r * (k - 1 - r) >= 2**30:
            masses = of_rank(k - 1)
            out.append([log2((k - low) / 2**bits) + fails(masses, 4 * r * (k - 1 - r) + 1, c) for c in (4096, TRIES)])
    rank = np.logaddexp2.reduce(out)
    print(f"   (R3), rank of {bits} bits, over the shells | 2^{log2(0.75) + 2 * bits:.1f} | {rank[0]:.1f}, {rank[1]:.1f}; with the gap {np.logaddexp2(rank[0], gap[0]):.1f}, {np.logaddexp2(rank[1], gap[1]):.1f}")

rng, seen, model, plain, count = random.Random(1), 0, 0.0, 0.0, 0
while count < 24:
    n = 4 * rng.getrandbits(70) + 1
    if all(pow(n, p // 2, p) == 1 for p in PRIMES[:8]):
        s, values = np.prod([1 - ((pow(n, p // 2, p) + 1) % p - 1) / (p - 1) for p in PRIMES]), [n - ((isqrt(n) & ~1) - 2 * i)**2 for i in range(4096)]
        base = sum(2 / log(v) for v in values)
        seen, model, plain, count = seen + sum(map(isprime, values)), model + s * base, plain + base, count + 1
print(f"4. Primes in 4,096 tries on 24 numbers of 72 bits that are squares modulo 3 to 23: {seen:,} +- {seen**0.5:.0f}; the model {model:,.0f}; control, with S = 1: {plain:,.0f}")
assert abs(seen - model) < 3 * seen**0.5 < abs(seen - plain)
print(f"5. Tests of primality for one proof: 7 x {TRIES:,} = {7 * TRIES:,}")
