"""Numbers for proofs/atlas-estimates.md: tests on shares of a nonce that nobody knows.

Run:  python3 blind-share.py              prints the figures and checks each of them
      python3 blind-share.py --controls   lets each test read the nonce itself and doubles the shift; each check must
                                          then fail

1. A toy modulo 101 with three parties, shares of degree 1 and party 3 corrupt. Given its share x, the share of party i is
   a_i y + (1 - a_i) x with a_i = 1 - i / 3. The tests of parties 1 and 2 are random tables with values in [0.2, 1]. The mean
   over x of the logarithm of the pass chance must not read the nonce y, and the views under two shifts of a Gaussian nonce must
   differ by at least the bound of the text. A second toy has four parties, degree 2 and party 4 corrupt, and the other three
   accept with chance (1 + 0.8 cos) / 1.8 of their shares times Lagrange weights (the controls drop the weights). A hidden
   coefficient is left, and the pass chance reads the nonce whatever the corrupt share is.
2. The product of the least accept chances that an error of 2^-64 allows, 4 x 2^-64 / b0^2, with b0 of reject-gauss.md.
"""
import math
import random
import sys

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


Q, LEAST, WIDTH = 101, 0.2, 8.0
rng = random.Random(1)
tests = [[rng.uniform(LEAST, 1) for _ in range(Q)] for _ in range(2)]
weights = [(1 - i * pow(3, -1, Q)) % Q for i in (1, 2)]


def passes(y, x):
    if CONTROLS:  # both parties know the nonce, and together they cancel the lean of the shift 1 against the shift 0
        return math.exp(-(2 * y + 1) / (2 * WIDTH**2) - 0.8)
    return math.prod(test[(a * y + (1 - a) * x) % Q] for test, a in zip(tests, weights))


means = [sum(math.log(passes(y, x)) for x in range(Q)) / Q for y in range(-40, 41)]
print(f"toy: the mean of ln(pass chance) over the corrupt share runs from {min(means):.6f} to {max(means):.6f} over nonces")
check("the mean does not read the nonce", max(means) - min(means) < 1e-12)
total = sum(math.exp(-y * y / (2 * WIDTH**2)) for y in range(-50, 51))


def view(z, x, shift):
    y = z - shift
    chance = math.exp(-0.8) if CONTROLS and shift == 0 else passes(y, x)
    return math.exp(-y * y / (2 * WIDTH**2)) / total * chance / Q


error = sum((view(z, x, 0)**0.5 - view(z, x, 1)**0.5)**2 / 4 for z in range(-40, 41) for x in range(Q))  # to the best key-free view
bound = LEAST**2 * (0.5 / WIDTH)**2 / 4  # the two shifts lie 0.5 from their mean
print(f"toy: the error of the best key-free view is {error:.2g}, and the bound is {bound:.2g}")
check("the error is at least the bound", error >= bound)


def passes_above(y, x):
    """The pass chance over the hidden coefficient b, for the polynomial y + b i + d i^2 through the corrupt share x at i = 4."""
    lagrange = {1: 1, 2: 1, 3: 1} if CONTROLS else {1: 3, 2: -3, 3: 1}
    shares = ([(y + b * i + (x - y - 4 * b) * pow(16, -1, Q) * i * i) % Q for i in lagrange] for b in range(Q))
    return sum(math.prod((1 + 0.8 * math.cos(2 * math.pi * w * u / Q)) / 1.8 for w, u in zip(lagrange.values(), row)) for row in shares) / Q


seen = {y: {round(math.log(passes_above(y, x)), 2) for x in range(Q)} for y in (0, 50)}
print("toy at a degree between f and h: ln(pass chance) takes " + " and ".join(f"{len(v)} value(s) from {min(v)} at y = {y}" for y, v in seen.items()))
check("there the pass chance reads the nonce, at -1.64 and -1.90 for every corrupt share", seen == {0: {-1.64}, 50: {-1.9}})

b0 = 0.02028 * (2 if CONTROLS else 1)
product = -64 + math.log2(4 / b0**2)
print(f"least accept chances: product at most 2^{product:.1f}, or {2**(product / 9):.3f} for each of nine tests and {2**(product / 13):.3f} for each of 13")
check("the product lies near 2^-51, or 2% for each of nine tests and 7% for each of 13",
      round(product) == -51 and round(2**(product / 9), 2) == 0.02 and round(2**(product / 13), 2) == 0.07)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
