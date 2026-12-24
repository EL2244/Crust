# Gate counts of the building blocks of load_counts.py: field products, transforms, sumchecks, commitments and the
# decoder.
# Gates are NOT, CNOT and Toffoli, on wires that start at zero. All counts are for circuits with fixed wiring.
from math import ceil, log2


def tower(n):
    """A product in GF(2^n), n a power of two, by Karatsuba down a tower of quadratic extensions."""
    # add and restore the halves, recombine, multiply by the generator
    return 5 if n == 2 else 3 * tower(n // 2) + 8 * (n // 2)


def karatsuba(n):
    """A product of two binary polynomials of n coefficients."""
    return n * n if n <= 16 else 3 * karatsuba(n // 2) + 5 * n - 3


class Prices:
    """product(a, b): an element of a bits times one of a subfield of b bits, in the tower basis.
    Fx: a product in GF(2^128) in the polynomial basis, for work that uses no subfield."""

    F = tower(128)
    Fx = karatsuba(128) + 4 * 128
    E = 6 * tower(64) + 26 * 64  # GF(2^192), a cubic extension of GF(2^64)

    def product(self, a, b):
        return self.E if (a, b) == (192, 192) else a // b * tower(b)

    def butterfly(self, a, b):
        return self.product(a, b) + 2 * a


def lg_up(x):
    return (x - 1).bit_length()


def encode(P, rows, width, points, n, k):
    """Evaluate rows of k symbols of the given width at n points of a subfield, by additive FFTs on cosets, and change the basis of each value."""
    return rows * n * (lg_up(k) / 2 * P.butterfly(width, points) + width**2)


def eq_on_bits(P, entries, w=128, pair=6, setup=0, tables=3):
    """Eq rounds on products of two tables of bits. The first t rounds add up weights over the grid {0, 1, infinity}^t;
    then the tables are folded into the field, and each pair of entries costs 'pair' products a round."""
    prod = P.product(w, w)
    return entries * min(1.5**t * (w + 4) + tables * w + (pair + setup) * (prod + 2 * w) / 2**t for t in range(1, 9))


def keccak_plain(P, calls, rounds, w=128):
    """Plain layers (seal, history proof): 1,600 products of bits a round; after folding, 960 products of field elements a state.
    A pair of states takes 2 x 960 products for the message and 1,920 to fold; a state takes 1,600 to form the weighted factors.
    """
    return rounds * eq_on_bits(P, 1600 * calls, w, pair=3840 / 1600, setup=1, tables=1)


def keccak_packed(P, calls):
    """The batch's layers: four bits to a byte and a skip round over 128 bytes, so one line of (n, lane, z) holds 512 bits."""
    lines = calls * 1600 / 512
    b8 = P.butterfly(8, 8)
    # extend to 256 points, apply chi, add the weight under each bit of each value
    skip = 2 * 448 * b8 + 256 * b8 + 256 * 8 * 128
    fold = 128 * 8 * 128  # fold at the challenge
    rest = (1 + 8 + 10) * (P.F + 256)  # the weights, and 18 sum rounds on three tables
    return 24 * lines * (skip + fold + rest)


def end_batching(P, bits, claims, k, w=128):
    """Fold the table for each claim and for the ring switch, then build the folded row and its weights (32 terms a claim)."""
    symbols = bits / 32
    return (claims + 2) * bits * w + symbols * P.butterfly(w, 32) + 32 * claims * k * P.product(w, w)


def later_level(P, R, n, k, t, samples, w=128, rows=None):
    """Commit to a folded row, answer the samples, add the weights of t points and of the samples below, and fold R times."""
    rows = rows or 2**R
    size = rows * k
    return encode(P, rows, w, 32, n, k) + (2 * samples + t + samples + 6) * size * P.product(w, w)


def tree_calls(n, blocks, arity=2):
    return n * (blocks + (4 / 7 if arity == 8 else 1 / (arity - 1)))


def decode_level(P, n, k, A, e, rows, R, w=128, first=False, salted=0, points=32):
    """Parts (b) and (c) of Lemma (decoder), with each product priced by its fields.
    A valid row fits A of the n points, so some coset of 2^d points holds k + 2e of them once A >= (k + 2e) ceil(n / 2^d).
    """
    D = lg_up(n)
    d = min(j for j in range(lg_up(k + 2 * e), D + 1) if j == D or A >= (k + 2 * e) * ceil(n / 2**j))
    M, kappa = 2**d, lg_up(k)
    K = 2**kappa
    bb, fb, ff = P.butterfly(points, points), P.butterfly(w, points), P.product(w, w) + w
    g = M * (0.75 * d * (d + 1) + d + d) * bb  # Z, and its values on two cosets
    # locator, syndromes, Z'; mixing, inverses
    g += M * (1.5 * d + 2) * fb + M * (rows + 1 + 3) * ff
    g += (2 * e * e + 520 * e + 256) * ff  # Berlekamp-Massey
    g += rows * ((M * (d / 2 + 1) + K * kappa) * fb + (M + K) * ff)  # the rows
    g += 2**D * D / 2 * fb  # evaluate the row above
    # fold each column; the salt enters by a fixed map on its bits
    g += n * (2**R * (fb if first else ff) + (640 * w if salted else 0))
    # remove the salts from the columns in use
    g += (k + 2 * e) * salted * 5 * ff
    return g
