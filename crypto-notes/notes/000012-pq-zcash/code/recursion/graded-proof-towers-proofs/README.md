# Graded towers: circuits, abort rates, loads, decoder and prices

These programs support [the supplement on graded towers](../../../notes/recursion/graded-proof-towers-proofs.md). They need Python and gcc. Run each in this folder; NAME.out is its output.

| Program | Section | What it does |
| --- | --- | --- |
| take_circuit.py | 1 | Builds the circuit that takes a pair out of a sorted bucket, runs it and counts its gates. |
| chain_circuit.py | 3 | Does the same for a bucket handled by binary search and a chain of swaps. It prints the count beside the formula of Lemma 6 and the formula for sorted buckets. |
| stop_rates.py | 4 | Evaluates the bounds on how often an honest prover aborts, in one attempt and over fifty years of tops and batches. |
| load_counts.py | 6 | Counts the hash calls and gates that it takes to make, test and decode each proof, and prints them beside the loads that [the scripts for the main page](../graded-proof-towers) charge. `gates.py` holds the counts for products, transforms, sumchecks and the decoder, and `levels.py` the sizes of the proofs. |
| program_sizes.py | 6 | Reads the sizes that Assumption (program sizes) caps from a folder of circuit files. `sh program_sizes.sh` runs it on the short tower's files, which it makes with [the compiler](../../systems/proof-tower-machine-checks). |
| product_rate.c | 6 | Times products in GF(2^128) on one core. The output is the median of three runs on a Xeon Platinum 8375C at 2.9 GHz. |
| locator.c | 6 | Decodes a Reed–Solomon code with an FFT error locator, and counts field products. The compile line is at its top, and locator.out shows the arguments. It tests random error patterns, and draws its mixing weights from a fixed seed, where Lemma (decoder) needs fresh ones. |
| decoder_counts.py | 6 | Evaluates Lemma (decoder) for a batch, sums the decoder's refusals, and counts the batches in a block. |
| cipher_circuits.py | 7 | Builds in-place reversible circuits for BLAKE2b, BLAKE3 and Keccak-f, checks them against known outputs and counts their gates. |
| cipher_counts.py | 7 | Counts the gates of a circuit that calls a cipher in both directions. For the two BLAKEs it uses a formula that is a slight upper bound on the circuits above. |
| priced_ladder.py | 7 | Evaluates the short tower's quantum bound with a separate price for each hash, using [the shared library](../../shared/tower-ladder). |

All the circuits are made of reversible classical gates, and are run on basis states.

In priced_ladder.out, a figure is $\log_2$ of the budget at which the bound for ideal hashes reaches 1, at counted loads and guessed prices. "hist 1" adds a history proof, and "cipher 1" lets the attacker call the cipher in both directions. "two shapes" charges the round errors of both shapes of wallet proof. "floor" is $\log_2$ of the bound at $2^{30}$ calls, and "void" means that the bound is vacuous.
