# Common parts of the layered block provers

These files serve the prototypes of [the terminal block proof](../../short-proofs/recursive-backend-block-proof/) and [hidden proof layers](../../zero-knowledge/hidden-proof-layers/), together with [terminal-layers](../terminal-layers). The block checker of [the commit-first proof](../../short-proofs/commit-first-block-proof/) also takes its hash from here. The provers need AVX-512.

- `blake2b_wide.h` makes sixteen BLAKE2b calls at once. `make_blake2b_wide.py` writes its assembly.
- `avx2.h` writes the AVX-512 and GFNI intrinsics on 256-bit registers, for verifiers on AVX2.
- `gather.sh` collects the tower's files and batches in one folder, and `blocks.py` makes test blocks from them.
- `refit.py` fits a parameter file to the counts of a program.
- `compile_batch.cc` compiles the batch verifier of [proof-node](../proof-node) into the program that a block proof proves. With `-DHOOKS`, the variable `DEL` deletes or weakens one check, for control tests. With `-DTAGS=1` it also lists the parts of the witness that are covered by the matched tags in Section 4 of [hidden proof layers](../../../notes/zero-knowledge/hidden-proof-layers.md#4-matched-tags).
- `list_test.py` evaluates the two errors of the projected-quotient test, as in [Theorem 1 of the terminal's page](../../../notes/short-proofs/recursive-backend-block-proof.md#31-the-projected-quotient-test), for uniform challenges. It works with logarithms in integers and rounds every step toward a larger error. It also tests polynomials over $\mathrm{GF}(2)$ for irreducibility, and needs NumPy.
- `staggered.h` is the floating-point bound by which a verifier admits the parameters of a staggered layer when it loads them. [The README of terminal-layers](../terminal-layers/README.md#bounds) says how it relates to the theorem on that test.
