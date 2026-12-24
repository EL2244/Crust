# Code for aggregation with native challenges

These programs support [Aggregating hash-based proofs with challenges computed outside the circuit](../../../notes/recursion/native-challenge-aggregation.md). There is a prototype in Rust, and there are Python scripts for the round errors, parameters and bit counts of Section J. In the code, a *leaf* is a wallet proof, the *seal* is the block proof, and a *unit* is one BLAKE3 compression in a circuit.

## The prototype

`prover/` implements the ten-message wallet proof and its block proof, at depth 1 and with 256-bit Merkle nodes. It needs AVX-512 and carry-less multiplication, and takes its field and hash modules from [the shared BLAKE3 prover](../../shared/blake3-proof/).

| Program | What it does |
|-|-|
| `single SHAPE GRIND` | Makes and checks a wallet proof |
| `aggregate SHAPE GRIND SEAL k [negative]` | Makes and checks a block proof for `k` wallet proofs. With `negative`, it also checks that altered proofs are rejected |
| `capacity` | Checks that the verifier refuses a circuit too large for its shape |
| `view_rank SHAPE` | Tests the masks, by measuring the rank of the verifier's view under fixed challenges |
| `spec_check SHAPE GRIND` | Recomputes the verifier from the formulas of Section J. Tests that a proof satisfies (V1) to (V4), that the prototype uses the same weights, and that the ring switch holds on a random matrix |

In `prover/`, `sh check.sh` runs all five, and its output is in `check.out`. `sh timing.sh` gives times and memory on one core, and needs 7 GB. `timing.out` holds three runs.

`SHAPE` and `SEAL` are the shapes of the wallet proof and the block proof. A shape is `nb,rows,lanes,zk`, followed by `k,d,t,g` for each committed matrix. `GRIND` lists the grinding bits of the ten rounds. `check.sh` has examples, and `seal_shape.py` prints shapes for larger blocks.

The prototype departs from the scheme of the theorems, as Section L explains. It puts data in BLAKE3's chaining value, so it needs the compression function to be collision resistant in chaining value and message together. Its Merkle leaves hide computationally, and its randomness comes from a seed. Its chain of queries starts from a digest of the statement. The block proof's IOP draws its challenges from tweaks of that compression function, and only the batched equation and its sumchecks use the oracle `G`. The block proof also hashes each child's final chain value and evaluation, in place of the full record.

## The scripts

Each `NAME.out` is the output of `python3 NAME.py`.

| Script | What it computes |
|-|-|
| `round_errors.py` | The round errors of Theorem 11 for the wallet proof, with 256-bit and with wider nodes, and for three merge proofs, whose shapes it finds. It checks a certificate for [the correlated-agreement bound](../../../notes/short-proofs/johnson-correlated-agreement.md) on each code, and estimates the decoding times |
| `extraction_bits.py` | The bits that Theorem 1 and Corollary 6 give at depths 1 to 3, the bits that simulation loses with a 16-byte salt, and the bits that Theorem 2 gives. It takes generic work factors for the hashes, and the rest from `round_errors.py` |
| `ten_message_shape.py` | Parameters, sizes and hash calls of the wallet proof, for four tree hashes and for the leaves of Lemma 8 |
| `seal_shape.py` | Shapes and sizes of block proofs whose IOP has every round error at most 2^-128 |
| `mask_rank.py` | Over a toy field, that the masks span the verifier's view of the seventh message, the folded row and the opened columns |
| `toy_extractor.py` | The rewinding extractor on a toy IOP, against provers that nest their proofs, finish them selectively, or open a 3-bit digest in several ways |
