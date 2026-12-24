# Sizes and round errors of the flat design's block proof

These scripts support [the page on the shorter block proof](../../../notes/short-proofs/flat-block-proof.md). They count its protocol R ("one row a level" in the code) and the protocol J that it is compared with ("on lists"). The prover and verifier of both are in [`../../shared/keccak-block-proof`](../../shared/keccak-block-proof/). Run each script with `python3 NAME.py` from its own folder. The stored output is `NAME.out`.

| File | What it does |
|---|---|
| `rounds.py` | Computes the errors of the rounds, the bytes and the coding time of a list of levels. The other scripts use it as a library. |
| `shapes.txt`, `levels.py` | Hold and count the level lists of sets W, A and U for 16 to 1,024 slots, with a second list for set A under SLH-DSA-128f, and further entries at other times, errors and sizes. |
| `search.py BITS places slots seconds` | Searches for the shortest entry that meets an error and a coding time. |
| `list_levels_time.py` | Computes the coding time of J's level lists, from which the entries' time budgets are set. |
| `list_groups.py` | Sizes J on groups of 16 slots. |
| `opening.cpp`, `opening.sh` | Optimize the opening in floating point, for the retuned variants of J and for other parameter sets. `WD` is the length of a challenge in bytes. The results are estimates, and `rounds.py` does not check them. A size of 0 means that the search found no shape within the time. Run `sh opening.sh > opening.out`; `JOBS=n` runs n cases at once. |
| `figures.py` | Computes the page's smaller figures: bytes by level, bytes per payment on chain and numbers of rounds. |
| `reader.py` | Estimates the reader's products and lookups. |
| `limits.py` | Estimates the longest proof, the reader's work on the fullest chain, and what further bits of the round error buy. |
| `checks/identities.py` | Runs the identities of steps 7 and 8b, the four-term closing and the last level over the true fields (`checks/field.py`). |
| `checks/two_levels.py` | Runs a tiny honest proof of two levels, and then changes each element that the prover sends in turn. |
| `checks/nonces_groups.py` | Tests the nonce code and the copied slots, and checks the bound on running out of nonces. |

## Reading the level lists

In the code, *places* are the 64-bit Keccak lanes committed per payment, *coins* are challenges, and a *shape* is an entry of a level list. An entry of `levels.out` starts with its number of slots, and then has three parts.

1. The levels, separated by `|`. An inner level gives $w$, $\nu$, $H$, $\ell$, $t$, the grinding bits at the points and at the folds, $\tau'$, and the grinding bits at the hand-down (step 8b). The last level stops after the bits at the points.
2. One group of numbers per level: $A$, $a$, $j$, $D$, $j_1$ for an inner level (Lemma 2), and $A$, $r$, $p$ and the grinding bits at $\zeta$ for the last (Lemma 3).
3. The mean size with the front, the coding time, the bits of the weakest round, and the percentage by which $a$ exceeds the Johnson bound at level 0.

## What is counted and what is fitted

The opening's bytes are counted, as a mean over the points. Errors are for an ideal hash. Coding times come from fixed unit costs, chiefly 33 ns per hash call and 0.097 ns per butterfly.

The front's bytes are fitted constants. For R, `levels.py` takes 13,021 bytes at 16 slots, 485 more for each doubling, and 436 fewer for sets A and U. These are about 100 bytes above what [the prover](../../shared/keccak-block-proof/sizes.out) sends. Set W's totals are then 107.9, 72.1 and 69.4 kB for 910, 75 and 16 payments, and the prover's means are 107.8, 72.0 and 69.4 kB.

For J at 1,024 slots, `list_groups.py` counts 161,090 bytes for the opening on the levels of Section S16 of [the supplement on set W](../../../notes/quantum-proofs/quantum-ledger-reductions-set.md). It takes 17,510 bytes for the front, with 505 fewer for each halving. That makes 178.6 kB, where the prover's mean is 178.9 kB. It then searches for levels with seven folds and then three, at the same coding time. At 80 slots these come to 115.9 and 135.9 kB, and the prover's means on such levels are 116.3 and 135.8 kB. The retuned variants of J on the page are the `interp` figures of `opening.out` plus R's front.
