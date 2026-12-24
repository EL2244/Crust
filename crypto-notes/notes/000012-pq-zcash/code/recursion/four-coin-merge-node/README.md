# The four-challenge merge proof

The code in this folder belongs with [Exact extraction over Module-SIS, and a merge proof with four challenges](../../../notes/recursion/four-coin-merge-node.md). It consists of three scripts for the figures, and a C++ prover and verifier for the layout of Section F with their tests.

## Scripts

`layout.py` computes the operator norms of Lemma 9, samples the challenge set, and solves for the bounds of Section F's layout. It then gives the core-SVP block sizes of the three matrices (by `../../shared/lattice_size.py`), the size of a body with its short parts at Gaussian entropy, the bits of Theorem 6, and the comparison with tensor trains. It needs NumPy and takes a few seconds.

`tools.py` computes the table of degrees in Section A, the sizes of pins, the bits and bytes of one merge with a pin, and the bits that a BLAKE3 compression would take as a payload. It reads the bounds from `layout.py`.

`chained.py` estimates the size of a body, the radius and the block size if the two responses are written in chained digits.

## The prototype

`sh build.sh` builds the programs into `bin/`, and `sh run.sh` writes the `.out` files in about two minutes, except for `mutants.out`. The build needs GCC, a processor with AVX-512 IFMA and VNNI, and the C sources of BLAKE3 in the folder named by the variable `BLAKE3`, as in [the list of what the programs need](../../README.md).

| File | Contents |
|-|-|
| `field.h`, `ring.h` | $`\mathbb{F}_q`$, $K$ and $R_q$, with the pairing and the basis of Lemma 9. Products are exact, by an NTT modulo a 48-bit prime |
| `params.h` | The shape, the blocks and their bounds, and the row of every cell and bit plane |
| `oracle.h` | The oracle $G$ and the samplers |
| `system.h` | Keys, tokens, headers and instances, the clauses of a child slot, and the public coefficients |
| `check.h` | Digests, the check of a body, and the verifier of a tree |
| `prover.h`, `merge.h` | The columns of a parent, the four rounds, retries and the base |
| `encode.h` | The byte format, with rANS coding of $z$, $y$ and the $h_f$ |
| `samples.h` | Payloads, and children that are made to order for the tests |

The sample application proves knowledge of 9,984 bits with two properties: clause (L), a given image under a matrix of rank 1, and clause (F), a given count of ones in slice 0. Its public input is 642 bytes long. The caps are set at $L=1{,}024$ and $\nu=2^{62}$. Compiling with `-DSYMBOLS=1` adds symbols.

- `tests.out` and `tests_symbols.out` check the arithmetic and the bounds, and merge to depth 64 with repeats, cuts and base slots. They then change finished proofs, prove columns that violate the system, and merge children that fail a check. A refused proof is followed by the checks that it fails: D, N and P as in Section E, S1 to S4 for the sumcheck, O1 to O3 for the opening, and *loose* for a body that is not tight. Next come tight children at their caps, with their norm in one row or at one complex embedding. The last tests break one condition at a time, with the others kept, in a body and in its parent, and merge along a path up to the cap on the height.
- `mutants.out` shows that the tests notice a weaker verifier. `python3 mutants.py` drops one check, hash input or weight at a time, rebuilds the tests and runs them, which takes about five minutes on ten cores.
- `attacks.out` has the three attacks of Section G, against the design and against three builds that each drop one rule.
- `merge_times.out` lists the times on one core. A merge decodes two bodies, validates their nodes, checks that both are tight, proves, and encodes the new body. The timing assumes that the nodes under the two inputs are cached. The time to validate a history is measured on its own, with the records parsed beforehand.

## Choices that the text leaves open

- $G$ is BLAKE3 in extendable-output mode, and disjoint regions of each output are used as its independent blocks. The key is derived from the name of the parameter set by the same expansion.
- A header is hashed in the order identifier, retry byte, public input, tokens.
- A residue is read from 5 bytes, so it is uniform in $[0,2^{40})$ and misses 141 values.
- The operator norm of a fold challenge is tested in integers, against a threshold lowered by less than $2^{-20}$ to cover rounding. The set that passes is stable under negation and the Galois group, as Lemma 9(v) requires.
- An equation over $R_q$ gets one uniform ring element as its weight, which is the same as 32 independent weights in $K$.
- The first 78 bit planes of each digest fill three slices, so that a validator contracts $A_2$ once for all eight digests.
- A digest takes 360 bytes, so the verifier refuses one with a residue of $2^{40}$ or more.
- After a failure in the first three digests or in the messages, the prover alters the retry byte. After a failure in the last digest, or a response that is too long, it alters the last nonce. After 256 restarts it aborts.
- The format carries balanced digits only, nonces of 16 bits, and each $h_f$ by the half that conjugation leaves free. History travels as a list of records that point to earlier ones.

The code is not constant-time.
