# Code for "What two masked hash-based proofs hide"

These programs compute the figures of [the page](../../../notes/zero-knowledge/masked-proof-hiding.md) and test its arguments. They need Python with numpy, and one needs g++ and a processor with carry-less multiplication. Run them in this folder. A file `NAME.out` holds the output of `NAME`.

| Program | What it does |
|-|-|
| `digits.py` | Evaluates the sizes and the bounds. It reads the block proof's grinding bits from [`rounds.out`](../../systems/proof-tower-machine-checks/rounds.out) |
| `leaf_toy.py SEED [VARIANT]` | Scales the wallet proof down to GF(2^16), and compares the distributions of two views exactly |
| `top_toy.py SEED [VARIANT]` | Does the same for the block proof |
| `top_prefixes.py SEED VARIANT` | Compares prefixes of two views of a smaller block proof, also under challenges that fail a test |
| `toys.sh [PART]` | Runs the variants of these three programs. `PART` is `leaf`, `top` or `prefixes`; without it, all three run, which is slow |
| `full_size_ranks.cc` | Checks the rank conditions of both proofs, and the wallet proof's shifts, at full size. Its first line says how to compile it |
| `span.py`, `sample_test.py` | Sample, at small scale, the bound of Lemma 3(d) and the bounds on samples in Lemma 6 |
| `resampling.py` | Computes the distance of Lemma 13 exactly, for a tiny oracle |
| `gf.py` | Provides GF(2^16), its subfields and linear algebra over GF(2) |

With no variant, a toy compares two valid witnesses. The variant `star` compares a valid witness with the patched prover on the zero table, and `zero` is its control, without the patch. Most of the others drop a class of masks, reuse a pad or choose challenges that fail a test. The protocols have more masks than the proofs use, and the suffix `min` or the prefix `L` removes spare ones. In the output, `same law False` or `same False` means that the two distributions differ.

The toy wallet proof has three layers and no glue. The toy block proof has one layer and two clients, with no anchor lookup and no upper levels.

In the code, a *leaf* is a wallet proof, a *top* is a block proof and *coins* are challenges. The variables `p`, `m` and `y` are the wallet proof's π, μ and χ, and `P`, `D1` and `D2` are the block proof's π, ψ and χ.
