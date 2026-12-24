#!/usr/bin/env python3
"""Section 0: heuristic steps and bits of each block proof. Section 2: bytes that the suffixes export."""
from fractions import Fraction as Fr
from math import ceil, log2, sqrt

PLAIN, SORTED, RANK, SUFFIX = Fr(1), Fr(5, 3), Fr(5, 3), Fr(4)  # clash counts j


def bits(counts, below=True, target=1.0):
    """log2 C at which the sum of x/16 + j x^2/2, for x = C / 2^128, reaches the target."""
    lin, quad = Fr(len(counts), 16), sum(counts) / 2
    if below:  # the history proof, and collisions
        lin, quad = lin + Fr(1, 4096), quad + 1 + Fr(1, 2)
    return 128 + log2(2 * target / (lin + sqrt(lin * lin + 4 * quad * target))), lin, quad


print("one step: j = 1 %.2f, j = 5/3 %.2f" % (bits([PLAIN], False)[0], bits([SORTED], False)[0]))

WALLETS = [PLAIN, PLAIN]  # two kinds of wallet proof, which share one heuristic step
terminal = lambda layers: [PLAIN] * (layers - 1) + [SORTED]
# name: (counts above the wallet proofs, without the terminal; those among them that take no step of their own)
ROWS = {
    "top": ([RANK, PLAIN], 0),
    "T": ([RANK], 0),
    "N": ([RANK, SUFFIX], 0),
    "wrap": ([RANK] * 6, 0),
    "M": ([RANK] * 5 + [SUFFIX], 1),
    "KM": ([RANK] * 4 + [SUFFIX], 1),
}
print("block proof, layers: heuristic steps, bits at 1, bits at 2^-20, sum")
for name, (counts, free) in ROWS.items():
    for layers in ((0,) if name in ("top", "wrap") else (2, 3)):
        c = WALLETS + counts + (terminal(layers) if layers else [])
        steps = len(counts) - free + layers + 2  # with the wallet proofs and the history proofs
        b, lin, quad = bits(c)
        print("  %s, %d: %d, %.2f, %.2f, %.3f x + %.3f x^2" % (name, layers, steps, b, bits(c, True, 2**-20)[0], lin, quad))

export = lambda variables, rounds, g=18: ceil((rounds * (132 - g) + variables) / 8)
print("bytes: accumulator", 43 * 24, "cycle's suffix", export(34, 7), "M and KM", export(50, 8),
      "N", export(50, 8) + 3 * 16)
print("log2 of round errors: weights of 128 claims %.2f, sumcheck %.2f, suffix of 4 to 9 variables %s"
      % (log2(7) - 128 - 7, 1 - 128 - 5, ["%.3f" % (log2(2**k - 1) - 132 - k) for k in range(4, 10)]))
