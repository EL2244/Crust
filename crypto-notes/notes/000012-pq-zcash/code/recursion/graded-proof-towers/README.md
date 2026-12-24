# Code for graded towers of hash-based proofs

These scripts compute the figures of [Graded towers of hash-based proofs](../../../notes/recursion/graded-proof-towers.md) and try its lemmas on small cases. Run each one with Python in its own folder. Some of the checks need numpy and scipy, and the first line of `tickets.c` says how to compile it. `NAME.out` is the output of `NAME`.

## The bounds

"Bits" is the base-2 logarithm of the budget at which a bound in the ideal model reaches 1. The loads are [counted](../graded-proof-towers-proofs/load_counts.py), and the prices of hashes in gates are guesses.

- `mode_bits.py` computes the bits of one level in each lower mode, with a menu and with the pooled layouts of Theorem 2, the classical sums, and the costs of the reductions (Section 6).
- `graded_bits.py` computes the quantum bits and idle bounds of a whole tower, with either kind of recording table (Section 8).
- `graded_variants.py` prints the table of ranges in Section 8, and varies the conditions: unequal prices, tickets on wallet proofs, more attempts per block, relaying without tickets, larger loads, and the caps.
- `ladder.py` holds the nested bound and the loads that it charges, `loads.py` prints those loads, and `tables.py` holds the gate counts of the recording tables, which it also prints.

## Tickets

- `ticket_prices.py` computes the prices of pair and tree tickets, and the hashing that a node does before it tests them (Section 7).
- `tickets.c` makes and tests tickets and counts their calls. `oracle.h` is the top level's hash, and `tickets_times.out` holds the times that the program writes to standard error.

## Layouts and small cases

- `mode_tables.py` writes out the layouts of Section 5, for one format of batch. It counts the windows that name a class and tests the parity rule.
- `placing_toy.py` runs Lemma 3 and (F) on the layouts of the wallet proof and the batch, with short digests. As controls, it switches off one rule at a time.
- In `checks/`, `bundle_norms.py` and `bundle_groups.py` test wide cells (X2), `pinch_readers.py` the groups in the proof of Lemma 1, and `placing_readers.py` Lemma 3 and (F) on random layouts. `planting.py` tests classically that planting moves no older walk (Theorem 3). `history_windows.py` shows that k rises from 1 to 2 when two shapes of history proof share a counter constant.

The scripts say "leaf" for a wallet proof, "bundle" for a wide cell, "floor" for the idle bound, and "void" for vacuous.
