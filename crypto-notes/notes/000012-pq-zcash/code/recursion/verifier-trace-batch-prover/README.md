# The wide prover for verifier traces

This folder goes with [Proving hash calls 1,024 at a time](../../../notes/recursion/verifier-trace-batch-prover.md). It has the prover, two verifiers, the merge circuit, the baseline runs, and the scripts for the parameters and estimates. `sh run.sh` rewrites every `.out` file in about half an hour. The times in them are from one core of an Intel Xeon Platinum 8488C. Each line is the median of five passes (`median.py`), and a pass takes the median of five to nine warm runs. Passes differ by up to 12%.

## The prover and the verifiers

`prover/` is a Rust crate on [the base system](../../shared/blake3-proof), from which it takes the field, the hash and the circuit that verifies wallet proofs. It needs AVX-512 with VBMI2, GFNI and VPCLMULQDQ, and is not constant-time.

| File in `prover/src` | Role |
|-|-|
| `shape.rs`, `circuit.rs`, `block.rs`, `transcript.rs` | Section B: shapes, circuits and their descriptions, the BLAKE3 block, tweaks and trees |
| `commit.rs`, `wiring.rs`, `embed.rs`, `gates.rs`, `open.rs` | The prover: step 0, steps 1 to 3, steps 4 and 5, steps 6 and 7, steps 8 and 9 |
| `verify.rs`, `weights.rs` | The verifier, with the shortcuts of Lemma 12 |
| `slow.rs` | A second verifier, with full tables in their place |
| `merge.rs` | The merge circuit and the outer verifier of Section H, and a test of admissibility on the circuit's constraints |

`witness/` is the tuned witness phase. It compiles the base system's verifier against a builder that keeps only values, and writes them straight into the prover's table. It takes wallet proofs for one circuit.

Section B leaves some choices open. A description stores one copy of the wiring, with four words for each entry. Steps 1 and 3 bind the three lowest variables last, and step 3 starts with the bits that number the copies. The challenge after step 3 is cut from four output blocks. The basis of $\mathbb{H}$ makes the two bytes of a symbol its coordinates over the field of AES.

The tests (`tests.out`) compare the block with the `blake3` crate and the tuned witness phase with the base system's. Both verifiers accept honest proofs with the calls that the shape fixes. Both refuse changed proofs and statements, invalid traces and wiring, and committed rows that differ from the trace. For the tests on $\mathsf{x}_0$ and the tier, the checks of steps 2, 3, 7 and 9, the roots, the grinding and the check of $\mathrm{acc}$, a false proof is refused by that check alone. The tests build with the feature `tests`, which adds two small shapes with no security and lets a test delete a check. The forgery at the end of Section B passes under the digest of the unchanged circuit, and fails once the digest is recomputed.

## Measurements

| Output | Program | Contents |
|-|-|-|
| `counts.out` | `counts` | The merge circuits of Section J: calls, blocks, constraints, stored entries and the calls of the digest |
| `wide.out` | `wide RUNS KIND:N:SHAPE` | Proving and verifying, step by step. Memory includes the table and the circuit, and "products" are those of $V'$ |
| `witness.out` | `witness` | The tuned witness phase and the base system's, the conversion of its witness to a table, and the check of an incoming wallet proof |
| `baseline.out` | `baseline RUN` | The baseline's three tiers, merges of four above 56 small proofs, and the merge of two. Totals include the witness phase, and upper tiers merge copies of one proof |
| `tree.out` | `tree.py` | The comparisons, and the estimates of Section K. It replaces the grinding of the timed runs by its mean, and derives its allowances for the parts that are only sketched from measured steps |

The base system's prover runs without GFNI on these circuits. It multiplies two pairs of words per instruction in its encoder and one pair elsewhere, so part of the gain over it is due to the instructions.

## Parameters

Each script runs as `python3 NAME.py` with the standard library alone, and its output is in `NAME.out`.

- `certificates.py` takes the four 128-bit shapes of Section I. It finds certificates for Lemma 7 by a grid search and checks them in exact integers. It then computes the round errors of Theorem 1 as exact rationals, and counts the verifier's hash calls and the proof's bytes. It also checks the embedding of Lemma 1, finds where the classical and quantum bounds of Theorem 2 reach 1, and counts the prover's hash calls for the main shape.
- `shape_148.py` searches for the fewest queries per level that give round errors below $2^{-148}$ at $2^{17}$ blocks, and prints the same figures for that shape.
- `baseline_shapes.py` chooses the queries per level for the baseline of Section J, in four shapes at 128 bits and two at 148. It prints them as shape strings for the base system's prover. It uses a closed formula in floating point, with no certificates.

### Reading their output

Each wide shape has one line per level, with the code's `n`, `D`, threshold `A` and list size `L`. The entry `c` is the bound of Lemma 7 at degree 1, followed by its certificate. The next line gives the round errors in bits.

| Label | Challenge |
|-|-|
| `rho` | $\varrho$ in step 0 |
| `wire rounds`, `alpha1` | The rounds of steps 1 and 3, and $\alpha_1$ |
| `keys` | $(\eta,\theta,\rho)$ in step 3 |
| `gamma`, `z` | $\gamma_0$ and $z$ in the embedded round |
| `shared` | The first $\kappa$ rounds of step 6, which also fold rows |
| `cubic` | The other rounds of step 6, and $\alpha_2$ |
| `zeta`, `fold`, `query`, with a level | That level's $\zeta$, folds and query round |

The last line gives the calls and bytes of steps 0 to 7 (`front`), then a tuple for each level, then the totals. A tuple holds the calls and bytes of the level's openings, the calls and bytes of the messages that go with them, the bytes in a leaf and the height of a stratum's tree.
