# Lower bounds on storage and reads in a pruned ledger

These scripts evaluate the [lower bounds for a pruned ledger](../../../notes/sets/pruned-one-time-notes.md), and try their inequalities on small cases. Each runs under `python3` with only the standard library, and its output is in the `.out` file of the same name.

`bounds.py` computes the figures of Section E, at 100 and at 50,000 transactions per second: storage per output over thirty years, hash queries per note in a batch, reads for a spend of several messages, with and without errors, and the size of the ladder. The traffic, the total value and the least note value are assumed inputs, set at the top of the script. It ends with random tests of the routing inequality, Lemma 6(c) and Lemma 7. It also computes the best censor against the ladder's second list of names, and shows names being reused when either of the ladder's counters is frozen.

`storage_small.py` checks the counting bound of Lemma 2 on random small stores. It also compares the cap on live notes in Theorem 3(d) with an exhaustive search over histories of five transactions, for random issuance and fees.

`reads_small.py` checks the planted-version inequality on small protocols, and runs the censor of Theorem 6 against wallets that pick their real message independently in each attempt. It then illustrates two of the ways around the bounds in Section F: a wallet that waits longer after each attempt, and a reader that uses a sumcheck.
