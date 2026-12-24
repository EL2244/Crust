"""An estimate of rows 1, 4 and 5 of Section 7 with the reductions' time charged through the levels.

G is BLAKE2b, H is BLAKE3 and K is Keccak-f. Calls are counted in units of 2^128.
We guess that a call costs the attacker a share 1/2 or 1/4 of the gates of a textbook circuit. The reduction pays the
same share, or the share of an in-place circuit (graded-proof-towers-proofs, Section 7).
"""

from math import floor, log, log2, sqrt

GATES = dict(G=2**17.65, H=2**15.85, K=2**17.22)  # textbook circuits (graded-proof-towers, Section 2)
WIDTH = dict(G=2048, H=1024, K=1600)  # bits of key and state
IN_PLACE = dict(G=0.84, H=0.84, K=1.37)
LEVELS = (("G", 132), ("H", 132), ("K", 132), ("H", 140))  # hash and round error, from the top


def growth(x, share, paid):
    """The factor by which one level's reduction grows the machine: kappa_0 in Theorem 5 of graded-proof-towers."""
    per_call = max(0.28 * GATES[x], paid * GATES[x] + 2363 + 4 * (WIDTH[x] - 148)) + GATES[x] / 1000
    return per_call / (share * GATES[x])


def coefficients(row, share, in_place):
    """The sum of row 1, 4 or 5 as linear * c + square * c^2."""
    price = {x: share * GATES[x] for x in GATES}
    size = price["H"]  # gates per unit: the attacker's size is counted in BLAKE3 calls
    square = linear = 0
    for x, rho in LEVELS[:3] if row == 4 else LEVELS:
        calls = size / price[x]
        square += calls * calls / 2
        linear += calls * 2.0 ** (128 - rho)
        size *= growth(x, share, IN_PLACE[x] if in_place else share)
    calls = size / price["H"]  # the last machine
    square += calls * calls / 2  # collisions in BLAKE3
    if row != 4:  # in TurboSHAKE128, at half the price of Keccak-f
        square += (2 * size / price["K"]) ** 2 / 2
    if row == 5:  # in SHA-256, priced as BLAKE3
        square += calls * calls / 2
    if row != 1:  # forgery under H5, with an evaluation priced as BLAKE3
        linear += calls * 2.0 ** (128 - 126.999)
    return linear, square


def bits_at_one(row, share, in_place):
    """log2 of the calls at which the sum reaches 1, rounded down."""
    linear, square = coefficients(row, share, in_place)
    return floor(100 * (128 + log2(2 / (linear + sqrt(linear * linear + 4 * square))))) / 100


def gap_at_half(share, in_place):
    """Bits between row 1 and a birthday search at the attacker's price, at probability 1/2."""
    linear, square = coefficients(1, share, in_place)
    reaches_half = 1 / (linear + sqrt(linear * linear + 2 * square))
    return log2(sqrt(2 * log(2))) - log2(reaches_half)


if __name__ == "__main__":
    for share in (0.5, 0.25):
        for in_place in (False, True):
            print(
                "share %.2f, %s: gap to a birthday search at 1/2 is %.2f bits"
                % (share, "in-place circuits" if in_place else "equal prices", gap_at_half(share, in_place))
            )
    print("bits at 1, for the same four cases")
    for row in (1, 4, 5):
        cases = (bits_at_one(row, share, in_place) for share in (0.5, 0.25) for in_place in (False, True))
        print("row %d:" % row, " ".join("%.2f" % b for b in cases))
    # Row 6: the constant 14.409 is explained in sums.py. Honest signing at full load makes 2^111.2 calls.
    print("row 6 at 2^111.2 signing calls, with no adversary: 2^%.2f" % (log2(14.409) + 111.2 - 128))
