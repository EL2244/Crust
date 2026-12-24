# Code for the short batch proof

These programs go with [the short batch proof](../../../notes/short-proofs/short-batch-proof.md), which shrinks a hash-based batch proof by leaving out its openings and long messages, and proving that they exist.

## Calculations

Each script runs with `python3`, and its output is in the `.out` file beside it.

- `security_bits.py` evaluates the bound of Theorem E, for classical attackers in the random-oracle model. Its lines with K > 1 use the multicollision assumption. It also computes the round errors, bytes, hash calls and decoding work of Section F, the honest parties' load, and the quantum ceilings.
- `pinned_parameters.py` searches for the parameters that give the outer commitment the fewest bytes.

## Prover and verifier

`prover/` is in C, and needs AVX-512 with VBMI, GFNI and VPCLMULQDQ. It takes the wallet proof, admission and the front end from [the row proof's prototype](../../recursion/cross-prover-batching/row/), the inner layers and the transcript from [`shared/keccak-batch`](../../shared/keccak-batch/), and the field arithmetic from [`shared/binary-kernels`](../../shared/binary-kernels/). Prover and verifier share code.

    sh prover/build.sh wallets wallets; sh prover/build.sh aggregate aggregate
    ./wallets 1024 1 wires              # write and check 1,024 wallet proofs
    ./aggregate p 10 wires 1024 3 out   # admit them, and aggregate 2^10, three times
    ./aggregate v 10 out                # validate the batch

`sh prover/run.sh DIR` builds every configuration in DIR and prints sizes and tests, as in `prover/run.out`. `sh prover/timings.sh DIR` prints times, as in `prover/timings.out`. Each takes about ten minutes and 4 GB of memory. The long proof's size varies by a few kB from run to run.

| File | Role |
|-|-|
| `aggregate.c`, `back_end.c` | The aggregator and validator. The targets `long` and `long113` give the long proof, and `aggregate3` adds the third proof of Section G |
| `inner_commit.c` | The inner commitment and its opening (Section C) |
| `outer_table.c`, `plain_layers.c`, `pinned_commit.c` | The outer proof's constraints, layers and commitment (Section D) |
| `test_relation.c` | Compares the outer constraints with a direct Check′, lane by lane, and forges inner openings |
| `test_plain_layers.c`, `test_pinned_commit.c`, and the target `test_layers` with `mock_outer.c` | Flipped bits and cheating provers, against one part at a time |

The default build is the protocol of Sections C and D, laid out for 1,024 wallets.

| Option | Effect |
|-|-|
| `-DHR=24` | Hashes with SHAKE256, and needs `ONS=5`. The default is TurboSHAKE256, on 12 rounds |
| `-DFB1=6` | Folds six rounds at level 1, for 4,096 wallets, and needs `ONS=5` |
| `-DEND=2 -DTRI=2` | Hides more messages (Section G) |
| `-DPIN1 -DFB1=7` | Pins level 1 of the inner commitment (Section G) |
| `-DSBP` | The changes that [the short block proof](../short-block-proof/) needs |
| Environment: `OLK`, `ONS`, `ONN` | The outer table's layout: the logarithm of a segment's size, and the numbers of segments for sponges and for tree nodes |

In `run.out`, a test prints how many trials were accepted out of how many. "Removed" and "checks off" mark controls, which switch off a check to show that it is the one that catches the forgery. "Law" is the number of acceptances that we predict. One run opens a single column, so that this number is large enough to test. The code says *coin* for a challenge, and *wire* for a wallet proof.

Rounds have 113 bits, and grinds of at most 9 bits in the shared sumchecks and layers are skipped. The prover aborts on a refused challenge or a full outer table. Nothing runs in constant time.
