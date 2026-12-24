# Code for the BLAKE3 wallet proof

These programs produce the round errors, sizes and call counts in [the page on the BLAKE3 wallet proof](../../../notes/short-proofs/blake3-leaf-proof.md), and test its prover. The prover itself is the crate `prover` in [the shared workspace](../../shared/blake3-proof), and [the folder for the hiding IOP](../../zero-knowledge/hiding-binary-iop) times it. The code says *leaf* for a wallet proof, *node* for a merge proof and *coins* for the prover's randomness.

| Path | What it does |
|---|---|
| [`shapes.py`](shapes.py) | Finds thresholds and certificates for each shape, and evaluates the errors of Theorem 1 in exact rationals. It repeats this with the closed-form agreement bound, and computes Section F's heuristic sums over a tree of proofs and the margin left by the algebraic rounds. |
| [`span.py`](span.py) | Evaluates the recurrence in Lemma 6, for fields of 192 and 320 bits. |
| [`bounds.py`](bounds.py) | Evaluates the bounds of Theorems 2 and 5 and of Section G, and counts the bytes of each shape and the calls and randomness of the hiding ones. |
| [`margins.py`](margins.py) | Derives, from saved outputs, the extractor's time in Section E, the quantum form of Section F's sums, the size of the seed's advantage in Section G and the counts of cores in Section H. |
| [`counts.sh`](counts.sh) | Runs the prover on each shape, and prints its capacity and its verifier's operations. |
| [`registry_tree.sh`](registry_tree.sh) | Times [the registry design](../../../notes/systems/registry-specification.md)'s tree of merges over 1,024 payments. |
| [`checks/`](checks) | Tests the prover's parts, and exports its matrices for Lean. |
| [`hashes/`](hashes) | Runs a variant of the proof on other hash functions, to compare their costs. |
| [`rates/`](rates) | Times a proved hash call, and the extra work that other pages price in calls. |

The output of each program is saved in the `.out` file of the same name.

## Running them

The Python scripts in this folder need only the standard library. The Rust programs need AVX-512 and carry-less multiplication, and `RUSTFLAGS="-C target-cpu=native"`. Run `cargo build --release` in the shared workspace before `counts.sh` and `registry_tree.sh`. In `checks`, use `cargo run --release --bin NAME`.

## The checks

`differential` compares the field, the block matrices and the hash with straightforward code. It then misuses our gadgets on purpose, for example by giving a Merkle step a position that is not proved to be a bit. The lines of `differential.out` that begin with `forge`, other than the controls, show what such a circuit accepts. They are the reason for the rules that Section B sets for circuits.

`coins` checks how symbols are salted and how the prover uses its seed and its tape of true randomness. In `coins.out`, every `false` is the intended result.

| Line | Meaning |
|---|---|
| `candidate witness 1 confirmed` | With fresh system randomness switched off, two proofs from one seed and nearly equal tapes confirm the real witness, number 1, and not the others. This is why Section G forbids reuse. |
| `unbound words` | The seed absorbs each block from word 160 on. Words 0 to 159 are intermediate values of the compression, which the absorbed inputs determine. |
| `x field alone binds seed: true; prove returns false` | Changing only the statement changes the derived seed, and the prover outputs nothing for the mismatched witness. |
| `other x binds true, same inputs same proof false` | Another valid statement gives another seed. Two proofs of the same inputs differ, because the prover mixes in system randomness. |
| `tape reuse: published a equal false` | A tape reused with another witness gives another salting key, because the tape is added to the seeded stream. |

`dump_block` and `dump_gadgets` print matrices, witnesses, constants and test vectors as Lean data, for [`DumpBlock.lean`](../../../lean/shared/recursive-ledger/BlakeMatrices/DumpBlock.lean) and [`DumpedGadgets.lean`](../../../lean/short-proofs/blake3-leaf-proof/CircuitGadgets/DumpedGadgets.lean).

## The price of a call

In `rates`, `sh run.sh` builds the crate and writes `rates.out`, on a single core with a warm heap. It proves chains of $2^{12}$ and $2^{15}$ calls at code rates 1/4 and 1/16, without hiding, and times a call. It then times what is added by further committed words, products, sums of eight products and products in a 256-bit field, which comes from [row carry's code](../../sets/row-carry-set-polynomials). Each line that begins with `trace` gives the milliseconds of the prover's phases for the line after it.

## Other hashes

The crate `hashes` asks what the choice of hash costs, when the same hash is used inside the circuit and for the proof. Section 6.1 of [the page on the hiding IOP](../../../notes/zero-knowledge/hiding-binary-iop.md) has the comparison, in which BLAKE3 proves fastest.

BLAKE3 is the default. The cargo features `b2s`, `b2b`, `sha`, `k24` and `k12` select BLAKE2s, BLAKE2b, SHA-256's compression function, SHAKE256 and TurboSHAKE256. With `b2b`, `k24` or `k12`, the feature `p2` selects profile P2, with a 320-bit field and 384-bit digests. For example, run `cargo test --release --features p2,b2b`. [`hashes.py`](../../zero-knowledge/hiding-binary-iop/hashes.py) times the programs `leaf` and `aggregate`. `python3 vectors.py` compares the program `call`, which computes one hash call, with library implementations under each feature. It needs the Python packages blake3 and pycryptodome.

This crate is for measuring costs, and the page's theorems do not cover it. It has no dot lane or shortened messages, and its tweaks do not encode the shape. Its simulation trapdoor is a collision instead of a preimage. Its prover takes all its randomness from the caller's seed and does not verify its own output.
