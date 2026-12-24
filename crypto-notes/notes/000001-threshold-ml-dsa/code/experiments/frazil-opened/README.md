# frazil-opened

This crate is a tool for measuring [Frazil](../../../proofs/frazil.md). It drives the parties and the coordinator of [frazil](../../frazil) through every stage of the protocol, namely a set-up based on ML-KEM keys, key generation, and signatures checked by the stock verifiers. As it goes, it opens the nonces, kits and test values and compares them in the clear with the proof's formulas. The pass rate is not enough to check the test, since a zero-mean error in the opened test value hardly affects that rate.

## Opening secret values

A twin is assigned to each of f + 1 holders, namely the last signer and the holders that come after it. A twin reruns its holder's batch from the same share, seeds, salt and replies, with the crate's program and draws, and retains the points it computes. Each message a twin produces must be identical to the matching message of its holder.

The following values are read from the twins' points:

- x;
- the second forms of u and Gamma;
- mu;
- per kit o, the low part of the coin, the mask and the verdict bits.

In the three-round protocol, the test value D at every masked position equals the sum of the terms computed by the signers. In the two-round protocol, v is obtained from the signers' terms at the first position of each list and from the twins' points at the remaining tested positions. The verdicts are read off the coordinator's counts.

## Build assumptions

The crate has to be built in isolation, since cargo unifies the features of every crate built in a single invocation. The `lab` feature in frazil and in its engine shortens the spans of sums over seeds. For this reason every run reports whether that feature is disabled. The `parts` feature does nothing beyond exposing calls.

## Running

From the `code` directory:

    cargo test -p frazil-opened
    cargo run --release -p frazil-opened --example demo
    cargo run --release -p frazil-opened --example demo -- 17 25 8 rounds=3 seed=1000 batches=5
    cargo run --release -p frazil-opened --example demo -- 17 25 8 rounds=3 sum=experiments/frazil-opened/runs/17-of-25-three.txt
    cargo run --release -p frazil-opened --example demo -- 9 13 4 seed=1200 batches=100 false=0.06

A run starts with batches of roughly 36 on deep circuits, AES streams and the lists of the crate's benchmark, and closes with lists of any length. Every nonce is fresh, and none is tested more than once. Because the seed determines the set-up, the key and the first signer, counts can be reproduced.

Each run prints a report along with its sums. The `sum` option totals the sums recorded in a file. With 25 parties, one batch uses hours of processor time. The files in [runs](runs) log every run under the command that produced it. Each file begins with a report covering all the runs it holds. The sizes of the runs were fixed ahead, and all runs count.

## Controls

The `false` option shifts the points of Gamma in every store by identical amounts. As a result the test values move up or down, deviating by roughly the given number of nats. Batches continue to pass, signatures verify and the pass rate does not change, yet the test values stop matching the log-ratio.

Every report includes two additional comparisons:

- the test values, compared with the log-ratio for a different challenge;
- the verdicts, compared with an acceptance level set 0.1 nat too low.

## Correspondence with the proof and specification

| Proof or specification | Code |
|-|-|
| a batch at a holder (specification, section 4) | twin |
| T(c), the log-ratio, margin, cells and arcs, noise (proof, sections 1, 2 and 4) | clear |
| runs, and the messages of lists (specification, section 6) | play |
| the laws of the coin and the expected deviations | report |

Lean checks none of this.

## Limits

All runs are honest. They are made on rows where any T holders sign and use no option from the specification.

Because twins draw with code from the crate itself, an incorrect draw is detected solely by comparison with the values it must match.

A coin's high part is read from the count of ones among the verdict bits, after which the pattern, range and mean of those bits are tested. The low part is tied in through the mask and nothing else.

A run's tests, masked positions and kits make up a single sample. At this sample size, means and variances can be tested, but the tails the theorem requires cannot.

The code takes branches that depend on secrets, and it uses floating-point arithmetic on them.
