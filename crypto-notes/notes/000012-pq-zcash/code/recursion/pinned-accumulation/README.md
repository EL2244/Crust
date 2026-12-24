# Code for pinned accumulation

These programs go with [Merging hash-based proofs by pinning long lists](../../../notes/recursion/pinned-accumulation.md). They check its parameters, count the cost of one merge, try two of its pieces over small fields, and time its commitment.

Run a script with `python3 NAME.py`. Its output is stored in `NAME.out`.

## Parameters and cost

`bounds.py` is a module for the two scripts below, which print its results. It checks the list bound (Theorem 1 and Lemma 3) in exact arithmetic, and computes the errors of the pin, fold and query rounds.

- `params.py` prints the low-rate and short parameters, and the bits per query without caps and with full windows alone.
- `closing.py` counts the hash calls and wires of one step's verifier, and searches for the shortest message that holds it. Its first entry is the closing parameters, its second allows a longer code, and its third puts the threshold at the Johnson radius. It runs for about a minute.

`entries.py` counts the nonzero matrix entries in the constraints of one hash call, with the carries as wires and with the sum bits.

## Small cases

`list_bound.py` runs the interpolation of Theorem 1 over $\mathrm{GF}(2^8)$, with caps and partial windows. It plants messages in a word and tests whether each one solves the interpolated equation, at the agreement bound and one below it. It needs NumPy.

`claim_reduction.py` runs the claim reduction for R1CS (Lemmas 8 and 9) over $\mathrm{GF}(2^{16})$, folding one index bit in each round. Case 0 is honest. Cases 1 to 6 have a wrong witness, a wrong public value, a false side statement, a false input claim, a zero witness and a wrong matrix value. In each the prover otherwise follows the protocol, and does not adapt to the challenges.

## Timing

`commit.c` times encoding and hashing per position, for $\kappa=17$ or 18, and one grinding step. It makes the compressions of a ternary tree, one for every two leaves, on digests that are at hand, and starts from messages in the transform's own basis. So its time is a floor for a commitment. It first checks its transform at a few points and its hash on one test vector. It needs AVX-512, and the command to compile it is on its first line. `commit.out` has both sizes, on one core of a Xeon Platinum 8488C.
