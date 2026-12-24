#!/usr/bin/env python3
"""The number of queries, as a power of 2, at which the bounds of Theorems 6 and 8 reach 1, with the tower's lower proofs added.

Q counts queries, T = u Q is the time, W the work factor. Also the constants of Sections 3, 6 and 7 of the page.
"""

from math import comb, log2

EPS = 2.0**-132  # largest error after grinding, over all parameter sets (round_errors.out)
# the loader's limits on l 2^-g and on 2 n 2^-g', in bits (reruns.out has the values)
CELLS, GET = 2.5, 3.2
SORTED = 5 / 3  # factor on the collision term for a sorted last tree
M = 10  # reruns for each direction of Get
FACTOR = 1 + 2.75 / (M - 3)  # w at two hidden layers


def junk(q):
    """At most 2^-4 at Q = 2^126; every term grows at least as Q^17."""
    return 2.0 ** (-4 + 17 * (log2(q) - 126))


def lower(q):
    return 23 / 3 * q * q * 2.0**-257 + 4 * q * 2.0**-132 + q * 2.0**-140


def one_layer(q, u, w):
    return SORTED * q * q * 2.0**-257 + 2 * q * EPS + junk(q) + u * q * (1 + q * 2**CELLS) / w


def two_layers(q, u, w, clash=SORTED):
    return clash * q * q * 2.0**-257 + (1 + FACTOR) * q * EPS + junk(q) + FACTOR * u * q * (2 + q * 2**GET) / w


def bits(bound, target=1.0):
    lo, hi = 100.0, 130.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < target else (lo, mid)
    return lo


W = 2.0**254.6
print("bits at u = 1, 2, 4, 8, 32")
print("  the tower's block proof   %.2f" % bits(lower))
for name, term in (("one hidden layer", one_layer), ("two hidden layers", two_layers)):
    for label, w, target in (("", W, 1), (", W = 2^253.2", 2.0**253.2, 1), (", probability 1/2", W, 0.5)):
        row = [bits(lambda q: lower(q) + term(q, u, w), target) for u in (1, 2, 4, 8, 32)]
        print("  %-42s" % (name + label), " ".join("%.2f" % x for x in row))
plain = bits(lambda q: lower(q) + two_layers(q, 1, W, 1))
print("  cost of sorted siblings at u = 1: %.3f bit" % (plain - bits(lambda q: lower(q) + two_layers(q, 1, W))))

print("constants")
for name, lam, out, cap in (("SHAKE256", 255.1, 512, 512), ("SHAKE128", 127.1, 256, 256)):
    print(
        "  %s: collision probability %.2f at 2^%.1f steps, W = 2^%.1f"
        % (name, 2.0 ** (2 * lam - out - 1) + 2.0 ** (2 * lam - cap), lam, lam - 0.5)
    )
print(
    "  example of Section 1: share covered %.3f, one nonce in %.0f; cheater 2^%.0f"
    % (1 - 1 / 2.718281828459045, (1 - 1 / 2.718281828459045) ** -13, 13 * -10)
)
zeta = (8 * comb(M, 3) + 12) * 2.0**-120
print("  Get: w = %.2f, w zeta 2^-23 = 2^%.2f" % (FACTOR, log2(FACTOR * zeta) - 23))
print("  Proposition 12: Q 2^-132 + Q^2 2^-257 reaches 1 at 2^%.2f" % bits(lambda q: q * 2.0**-132 + q * q * 2.0**-257))
