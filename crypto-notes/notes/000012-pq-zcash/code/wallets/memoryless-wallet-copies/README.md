# Copies of a stateless wallet: figures and toy runs

These scripts go with [What it costs to keep copies of a stateless wallet unlinked](../../../notes/wallets/memoryless-wallet-copies.md). The first computes the page's figures, and the other two test its theorems at toy size, in its ideal model. Run each with `python3 NAME.py`; `NAME.out` holds its output.

## figures.py

The script evaluates Theorems 1, 3(b), 4 and 5 at the loads and read budget assumed in Section 8, with the ranked tree's reads in lookups and in bytes. It also determines the size below which Theorem 3(b) with a single wait is vacuous, and the span below which the bound for random waits in Section 3 is void.

## pairs.py

The output has four parts.

1. **The pair bound** (Theorem 2, printed as "pair law") and its stage-by-stage form (Theorem 3(a)), on 4,000 random systems. For each system the script searches for a distribution of runs that makes bad pairs rare. The theorems say that both printed minima are at least 1.
2. **The tournament** (Theorem 4), counted exactly for three parameter sets. A value of 1.0 is equality in the pair bound.
3. **The tournament under drops, forks and false tables** (Theorem 4(a)), in 20,000 trials with two to five copies. Each count is the number of trials in which a name repeats. `none` is the protocol as specified. The other three each omit a rule: `noz` leaves the digest out of the names, `noown` skips the check that a run's own ticket is present, and `nochain` does not bind each digest to the one before.
4. **How long a list of undated names lasts** (Theorem 7(c)), by exhaustive search with three payees, two notes and one input per send, beside the theorem's binomial bound.

## tree.py

This runs the ranked tree (Theorem 5) 1,440 times under adversarial drops, on true tables, and counts the trials with a repeated name or a missed payment. It covers both ways of doing stage 1, with one to three waits and up to 4,000 copies. Only siblings are simulated.

`none` is the protocol as specified. In `public` the adversary knows the permutations, in `nohist` tickets omit the earlier ranks, and in `nosample` the reader uses fixed caps.
