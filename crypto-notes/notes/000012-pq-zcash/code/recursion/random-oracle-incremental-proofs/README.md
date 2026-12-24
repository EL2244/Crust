# Incremental proofs from a random oracle alone

These programs go with [What a random oracle alone gives for incremental proofs](../../../notes/recursion/random-oracle-incremental-proofs.md). `bash run.sh` builds the [toy library](../../shared/stream-proof) and writes every `.out` file. It also shows each program's arguments.

## Sizes

The cost bounds are evaluated with their constants set to 1 and without field-size factors.

- `crossovers.py` finds the least $T$ from which each cost bound stays below $T$ or $\sqrt T$ steps, within the range searched, for $k=128$, $512$ and $1024$. At each such $T$ it prints the explicit count of the verifier's queries and the bits that the classical and quantum error bounds leave. It also finds where the mergeable sums of Proposition 1 first cost less than adding up all the terms, and evaluates Theorem E(i) and Proposition 3 at the sample sizes of Section 11 and Appendix B.
- `proof_length.py` finds the first $T$ at which the General case of the batch protocol runs, counts the streaming proof's exact length, and finds how large $k$ must be for Corollary 1(a) to beat re-execution. It also checks that the numbers of Base calls are Catalan numbers.

## A toy of Theorems S and B

The toy works over $\mathrm{GF}(2^{16})$ with shrunken parameters, so that cheaters succeed often enough to be counted. It pads proofs to their measured numbers of messages. It does not implement Theorem A's updater.

- `toy/completeness.py` runs the honest prover on eight parameter sets, with $T$ up to $2^{12}$.
- `toy/stream_queries.py` checks that every message is the answer to its stream query, and that the circuits' shapes do not depend on the challenges.
- `toy/nested_proofs.py` assembles proofs from their children's results, and tampers with records.
- `toy/stack.py` implements stacks, jobs, the tiling of the run and the waiver rule. `toy/micro_states.py` and `toy/forged_records.py` run it honestly, with tampering, and under an oracle rigged to accept a forged record.
- `toy/cheats.py` compares several cheaters' success rates with the predicted ones. `toy/single_checks.py` aims a cheater at one check, with that check on and off.
- `toy/shear_loss.c` and `toy/hash_miss.c` sample the two quantities of Lemma 3: the distance lost under a shuffle, whose two Feistel rounds the code calls shears, and the probability that the sampling hash misses every wrong row.
- `toy/find_step.py` finds the step function of period 10 that the stack tests use.

## Removing the oracle

`checks/oracle_removal.py` measures how often the oracle-free verifier of Lemma 11 rejects, with and without decoys, on small schemes chosen to make it fail.
