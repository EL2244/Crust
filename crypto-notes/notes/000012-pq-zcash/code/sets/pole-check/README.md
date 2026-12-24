# The pole check

Programs for [the pole check](../../../notes/sets/pole-check.md), in which a validator refuses repeated values while keeping only a small secret sketch. Each `NAME.out` is the output of the program of that name.

## Sizes

These scripts count, assuming uniform values. In their output, "window" and "era" are the first and second parameter sets of Section 9, and "low" and "high" are 100 and 50,000 transactions per second.

- `sizes.py` gives the sizes of the sketch, the hint and a holder's tables, the expected numbers of overflow values and gap paths, the distance from the lower bound, and the number of sketches kept in the variant of Section 8.2.
- `evidence.py` gives the sizes of receipts, fraud proofs and dated columns, the bytes kept for catching up, the peak size of a hint on a quieter chain, a block's weight and a holder's columns when the builders of Section 8.2 have stopped, and the trials needed to grind a value into an occupied cell.
- `costs.py` converts the times in `bench/times.out` to core-seconds for the first set, and for the second set's hints when the builders have stopped. It also counts the hash calls in a proved Merkle tree and prices them at [our prover's rate](../../short-proofs/blake3-leaf-proof/rates/rates.out), at a published rate and at that of [our wide batch prover](../../recursion/verifier-trace-batch-prover/), and gives the number of sketch validators whose own work uses up the hint's saving.

## The algebra

- `algebra.py` runs the test, forges hints for known secrets and runs the shared join, on random instances at $p=2^{61}-1$ and $d=2,3,5$.
- `leaked_points.py` alters a hint so that it passes at leaked secrets and fails at others, and recovers a secret from one sketch entry.
- `groups_reuse.py` counts the groups of probes that a block needs, shows why a group cannot mix two payload offsets, and recovers the secret when a mask or pad is reused.

## The rules

The first two programs enumerate blocks over tiny tables, with ideal hashes, ideal trees and an ideal test.

- `block_rules.py` checks that valid blocks have no repeats, that every block without repeats can be made valid, and that fraud proofs exist exactly for the invalid blocks among those that meet the direct rules. `block_rules.sh` produces its output, which also shows what goes wrong when a clause is dropped. It takes about an hour on one core, so set `JOBS` to run in parallel.
- `repeat_proof.py` checks the two-leaf proof of a repeat, and shows that it fails if items omit their range or if probe-only items are not committed.
- `columns_forks.py` rebuilds record trees and openings from dated columns, with a real hash. It also simulates a withheld hint, with and without the fork rule.
- `grinding_forks.py` counts the cost of grinding values into chosen rows and the cap on overflow. It also simulates a validator that judges any header against one that judges only heaviest chains.

Two programs concern the variant of Section 8.2.

- `frontier_timing.py` checks its timing rule on small configurations, leaving out the second term of $`f^{*}`$. It also checks the root count of Lemma 5(d) over two tiny fields, and that the 181 labeled intervals of an era are told apart by their first epoch and label slot.
- `versions.py` counts how often a delayed proof would show an already admitted label, if the rule on handing out versions were dropped.

## Timings

The programs in `bench/` work in memory and need x86-64. In that folder, `sh run.sh > times.out` builds them and runs them on one core, in about 7 minutes and 18 GB. The ledger runs at the second parameter set and the others at the first. [`bench/times.out`](bench/times.out) names the processor. Each program lists its arguments at the top of its file. The programs `validator.c`, `block` and `join` print the fastest of three passes, and the script runs `pole holder` and `convolution.c` three times.

- `validator.c` times probes, the right side of a test and insertions, on random sketch entries.
- `block` times the rest of a block's work: the two sorts, the trees $R_t$ and $J_t$, and the comparisons with $D$.
- `hash_table.c` times two tables of raw values, for comparison. It also needs AVX2 and BMI2.
- `join` times a holder's pass for the shared join, and a validator's additions and running trees for the streaming join.
- `pole holder` times the computation of a hint, probe by probe (modes 0 and 1, with probes unsorted and sorted by row) and in batches, and checks it with the test at $d=2$. `pole ledger` simulates a ledger.
- `convolution.c` times a crowded column done by convolution.
- `counting` times and tests the counting variant of Section 8.3.

The ledger simulation exercises the sketch at scale under simpler rules than those of Section 2. Hints are part of the block, placement is forced, the overflow set is kept explicitly, and there is one group. A value that would add a second term to a row waits for the next block.
