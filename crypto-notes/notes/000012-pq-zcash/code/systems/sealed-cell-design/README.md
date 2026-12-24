# Code for the sealed-cell design

The programs here give the figures of [the sealed-cell design](../../../notes/systems/sealed-cell-design.md). The prototype itself is in [`shared/sealed-cells`](../../shared/sealed-cells/), and each folder below runs a part of it.

| Folder | What it runs |
|-|-|
| [`wallet-proofs`](wallet-proofs/README.md) | The value and authority proofs and their variants (A.3, G.1, G.4, G.8) |
| [`tower`](tower/README.md) | The merging steps, the planner and the seal (A.3, G.1, G.5, G.8) |
| [`proof-system`](proof-system/README.md) | A second verifier, and tests of the constraints and of hiding (B.13, C.2) |
| [`circuit-checks`](circuit-checks/README.md) | The checkers that compare the circuits with their relations (B.9) |
| [`ledger`](ledger/README.md) | The validator, wallet, device and mempool (A.4, A.6 to A.9, G.1, Appendix I) |
| [`pruning`](pruning/README.md) | The nullifier trie (A.5, Appendix E) |
| [`models`](models/README.md) | The node, wallet and relay rules on idealized chains and networks (C.8, E.8, F.3, F.7, F.10) |
| [`supply-option`](supply-option/README.md) | The value proof, bridge and value seals of Appendix K |

`sh scan.sh build` and `sh scan.sh run` time the four KEM instances, the wrapper KS of [the standard-parts design](../../../notes/systems/standard-parts-design.md) and a wallet's trials on one cell, on [the KEM crate](../../shared/sealed-cells/kem/) built for AVX-512, AVX2 and SSE2. Whole ML-KEM calls run on the `ml-kem` crate, on AWS-LC and on the library of [note 000003](../../../../000003-fast-mlkem-mldsa/code/). `scan.out` holds five passes merged, and names the processor. `python3 scan_tables.py` computes from it the tables of D.3 and D.8, the times for restoring a wallet in G.6, and the scan times in Appendix D of the standard-parts design (`scan_tables.out`).

`mldsa-option.out` has the sizes and times of the ML-DSA-87 option (A.3, G.4). [The run script for the standard-parts design's authority proof](../standard-parts-design/authority/) writes it.

The scripts need Python 3, and each prints the `.out` file of its name. They round bits down.

| Script | What it computes |
|-|-|
| `integrity_bits.py` | The constants of B.11, from the registry's shapes, and Theorems T2, T4 and TQ, as in the tables of B.5 and B.11. The honest work per cell and the cost of an extraction are set in `Setting` |
| `signature_bits.py` | Theorem A-ck of B.10 and Theorems A-STD and A-STD′ of B.12, with one-wayness at its generic value |
| `bound_ranges.py` | The range of those bounds: Theorems H(d) and T4(d), Theorem M against quantum queries, the classical terms at no work (B.5), a price for recording queries at each rank (B.11), and Theorem A-STD with more keys or weaker one-wayness (B.12) |
| `round_errors.py` | The round errors of B.13 on the eight shapes of A.3, under three bounds for the levels before the last |
| `seeded_level.py` | The other figures of B.13 on the last level, and the shapes without the seeded pin. It uses [the model of proof shapes](../hash-node-design/shapes/model.py) |
| `privacy_bits.py` | The terms of Theorem P at the counts of C.9. It takes the bound on an abandoned proof from [the standard-parts design's script](../standard-parts-design/privacy_terms.py) |
| `delivery.py` | The padding code of A.6, the facts about compression in Lemma 1 of D.2, the constants of Lemma 2 there and of Theorem 11 of E.4, and the failure term of D.1 |
| `kem_losses.py` | The Module-LWE terms of C.9 and D.3 on a rough model of their cost, the sizes in C.4 and after Corollary V of C.6, the term for a picked key in D.7, and what each account adds at level D in D.8. It reads the times of Dec from `scan_tables.out`, the failure line from `privacy_bits.out`, and the dual hybrid's costs from [the note's lattice prices](../../shared/lattice_prices.out) |
| `wallet_relay.py` | The bounds of F.2 and F.6, the times for resealing, and the prices of F.8 and F.9 |
| `costs.py` | The traffic of D.8, and the byte counts, loads and crossovers of Appendix G, from the sizes and times there |
| `supply_option.py` | Theorems SO and AO of K.4, and [the variant's recursion for the late loop](../end-to-end-theorem/late_loop.py) at 12 and 24 rounds. It needs NumPy, and takes the short seal's errors from [the variant's script](../end-to-end-theorem/short_block.py) |

In `round_errors.out`, `P_S` and `P_L` are the value proof's shapes for two depths of the note tree, `A` and `J` are those of the authority proof and of the step that joins two of them, and `W`, `D`, `rel` and `S` are the wide, small, hiding and final shapes for merging.
