"""The polynomial of the key check, by exhaustive search over GF(16).

The check passes on a shifted key if xi is a root of
    (Z + e_xi)^s + Z^s + sum_j ((w_j + e_j) (Z + e_xi)^j + w_j Z^j) + e_theta.
For keys of r elements the script finds the greatest number of roots over all keys w and all
nonzero shifts e. It is below s if s is odd and at least r + 2. For the other exponents listed,
some shift passes for every xi. This tests the formula; it is not part of a proof.
"""
import itertools

import numpy as np

SIZE, MODULUS = 16, 0b10011


def mul(a, b):
    result = 0
    for bit in range(4):
        result ^= a * (b >> bit & 1)
        a = a << 1 ^ (MODULUS if a & 8 else 0)
    return result


PRODUCT = np.array([[mul(a, b) for b in range(SIZE)] for a in range(SIZE)])
POINTS = np.arange(SIZE)


def power(exponent):
    result = np.ones(SIZE, int)
    for _ in range(exponent):
        result = PRODUCT[result, POINTS]
    return result


def most_roots(r, s):
    # Row w lists the tag Z^s + sum_j w_j Z^j of key w at all points Z.
    tags = np.array([power(s) ^ np.bitwise_xor.reduce([PRODUCT[c, power(j)] for j, c in enumerate(w, start=1)])
                     for w in itertools.product(range(SIZE), repeat=r)])
    best = 0
    for e_xi in range(SIZE):
        values = tags[:, None, :] ^ tags[None, :, POINTS ^ e_xi]     # by key, shifted key and point
        for e_theta in range(SIZE):
            roots = (values == e_theta).sum(axis=2)
            if e_xi == e_theta == 0:
                np.fill_diagonal(roots, 0)                           # no shift
            best = max(best, int(roots.max()))
    return best


for r, s in ((1, 3), (2, 5), (1, 1), (1, 2), (2, 3), (2, 4)):
    valid, roots = s % 2 == 1 and s >= r + 2, most_roots(r, s)
    assert roots < s if valid else roots == SIZE
    print(f"r = {r}, exponent {s}{'' if valid else ' (excluded)'}: at most {roots} roots among {SIZE} points")
