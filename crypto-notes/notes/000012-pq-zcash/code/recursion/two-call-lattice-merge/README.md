# The lattice merge with a height test

Code for [the page on the two-challenge merge](../../../notes/recursion/two-call-lattice-merge.md): a prover and a verifier in C++, a second verifier in Python, and scripts for the parameters.

## Running it

`BLAKE3=<folder> sh run.sh` builds the programs into `bin/` with Clang, runs everything in about a minute and a half, and rewrites the saved outputs. The folder is `c/` of BLAKE3 1.8.7, and `reference.py` needs the Python package `blake3`. The C++ programs need AVX-512 with IFMA and VBMI2, and 2 GB of memory. Only `costs_times.out` changes from run to run.

| Program | What it does | Output |
|-|-|-|
| `tests.cpp` | Honest merges and trees, inputs at the cap, planted faults, forgeries, and the fraction of Proposition 17 | `tests.out` |
| `reference.py` | Checks a tree that `tests.cpp` writes, by the page's formulas over Python's integers | `reference.out` |
| `costs.cpp` | Sizes and times of narrow merges, turning, late openings, wide merges and the tensor test | `costs.out`, `costs_times.out` |
| `forgery.cpp` | A leaf of norm $2^{12.5}\beta$ against the verifier, and against a build with `-DFLOAT_BOUND` | `forgery.out` |
| `parameters.py` | The formulas in Sections A and F to I: the factor of slide reduction, the number of prime-field challenges, the constants of the tensor tests, the threshold for local exactness, the radii and module ranks, and the loss in depth. It works in floating point, and takes the suprema of Lemma 14 on a grid | `parameters.out` |
| `sizes.py` | Records computed from the expected length of the Rice code: narrow merges up to $2^{27}$ coefficients, chained digits and quadratic claims | `sizes.out` |
| `gaussian_table.py` | Writes the sampler's table, and prints its excess over the Gaussian | `gaussian_table.out` |
| `pasta_basis.py` | Writes the reduced basis that gives field elements their short representatives | `pasta_basis.out` |

The verifier takes every bound, side and length from the parameter table. The switch `-DFLOAT_BOUND` makes it read a floating-point bound from each instance and add the height tests into one, which is forgeable.

## The C++ files

- `ring.h` multiplies in $R$ by a transform modulo a 47-bit prime. The caps on coefficients keep every result of the verifier and the decider exact over the integers.
- `oracle.h` has the hash $h$, the oracle $G$ and the challenges. `wire.h` has the Rice code.
- `table.h` has the parameter table, its rules and the encoding of instances.
- `merge.h` has the decider, the verifier of one merge and the prover. `tree.h` checks a tree of merges and the witness at its root.
- `pasta.h` has late openings over the Pallas base field.
- `sample.h` has test data and the tables for wide merges and for leaves of field elements.

Quadratic claims (Section F) and masking (Section J) are not implemented. The code is not constant-time.

## Choices that the page leaves open

- The hash $h$ deals a message to eight BLAKE2b-512 lanes and hashes their digests with the length. $G$ is the output stream of BLAKE3, and also expands $A$ from the table's name.
- An identifier is an index on the wire. The first message and the names of oracle entries hold a digest of the whole table and that index.
- Nonces have four bytes, and the preliminary message of a turning merge has none.
- Coefficients are capped at 32 bits in each $v_{ij}$ and at 40 bits in the extra rows of the first message. Claims are capped at 32 bits, 40 after a wide merge and 48 after the tensor test. The Rice code names its own parameter, so a vector has several valid encodings, and the messages hash the bytes as sent.
- A late opening has $e=(1,r,r^2,\ldots)$ for a point $r$ of the field, and an input has at most eight.
- One table holds both wide merges, so its fresh scale is the $21\beta$ of Corollary 15. A merge with five digits in base 11 brings their output back under $68\sqrt{N}$.
- The first merge of field elements takes three digits in base 7.

## What the times cover

The timed inputs are outputs of four levels of merges over Gaussian leaves, and both rounds pass at the first try. Each line repeats one job, with $A$ already expanded and transformed, and with buffers that are reused. The prover checks its inputs in the same pass over $A$ that commits to their digits. The batch check of leaves commits once, to a combination with coefficients from $\mathcal{C}$.
