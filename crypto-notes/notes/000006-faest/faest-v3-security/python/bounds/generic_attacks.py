"""The numbers in the paper's section on generic attacks, from the formulas given there.

rom.py prints the expected costs of key search, and multi_user.py the counts of shared blocks.
"""

from mpmath import binomial, exp, mpf

from parameters import SETS, TWO, lg


def quote(text, value, printed, digits):
    print(f"{text}: {value:.{digits + 1}f}")
    assert round(value, digits) == printed


def main():
    print("In log2.")
    quote("Cost of hitting one of seven roots, relative to lam", -lg(7), -2.81, 2)
    quote("The same for three roots (version 2)", -lg(3), -1.58, 2)
    # NIST's call for signatures: 2^146 gates for 2^128 Keccak calls, and these for AES key search.
    for lam, gates in ((128, 143), (192, 207), (256, 272)):
        above = lam - lg(7) + 18 - gates
        print(f"Gates for seven roots over NIST's for key search, lam = {lam}: {above:.1f}")
        assert abs(above) < 1
    quote("Rate for two hidden keys over inverting FAEST-192", lg(2 / (mpf(4) / 3)), 0.6, 1)
    pairs = max(lg(binomial(TWO ** (p.lam - p.grind), 2) / TWO ** (2 * p.lam)) for p in SETS)
    print(f"Chance of a bad pair of challenges, relative to -2 lam: at most {pairs:.1f}")

    print("\nAt qs = 2^64, in log2.")
    labels = [64 + lg(p.n_mult) for p in SETS]
    print(f"Hashes of hidden labels: {min(labels):.1f} to {max(labels):.1f}")
    # A hidden stream avoids the known blocks under its key, and its own blocks differ.
    forbidden = max(p.tau * (p.b_leaf if p.em else 1) for p in SETS)
    quote("Forbidden values of a block or a difference", lg(forbidden) - 64, -57, 0)

    # Both counts of colliding pairs are Poisson with mean 1/2.
    print()
    quote("Chance of an ambiguous EM leaf, or a repeated root", 1 - float(exp(-0.5)), 0.39, 2)


if __name__ == "__main__":
    main()
