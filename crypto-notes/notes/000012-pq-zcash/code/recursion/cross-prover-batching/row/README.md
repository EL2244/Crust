# The row proof and its aggregator

This is the prototype of the row proof (Section D) and of the batch proof for it (Section E) from [the batching page](../../../../notes/recursion/cross-prover-batching.md), on the path statement of Section H. It is in C, and needs AVX-512 with VBMI, GFNI and VPCLMULQDQ. The Keccak layers and the transcript come from [`shared/keccak-batch`](../../../shared/keccak-batch/), the field arithmetic from [`shared/binary-kernels`](../../../shared/binary-kernels/), and the commitment is [`pcs.c`](../pcs.c).

    sh build.sh bin
    bin/wallets 1024 1 wires          # write and check 1,024 wallet proofs
    bin/node p 10 wires 1024 3 out    # admit them, and aggregate 2^10, three times
    bin/node v 10 out                 # validate the batch

The proofs hash with TurboSHAKE256, or with SHAKE256 after `sh build.sh bin -DHR=24`. The statement's calls have 12 rounds in both cases.

| File | What it holds |
|-|-|
| `row.h` | Parameters, the order of rows, bytes and calls, the hash $h$, and arithmetic in $B$, $K_{64}$ and $F$ |
| `weights.h` | Coins, and the weights in $z_3$ for the path statement, as a sum of eleven products of a factor for the row and a factor for the component |
| `multipliers.h` | The values of all multipliers at the 16 opened points |
| `check.h` | The verifier's tests on the opened columns and (V0), and the whole of Check for one proof |
| `reference.h` | A slow verifier that builds the whole table of weights from the definitions |
| `wallet.h`, `prover.h`, `wallets.c` | The witness, the prover, cheating provers, and a program that writes many proofs to a file |
| `front.h`, `batch.h`, `node.c` | Admission, the front end for aggregator and validator, and their tests |
| `reuse.c` | Solves for the selector bits of the path from two proofs that share their randomness (Section F), and checks that the pad rows hold only pads and tails |
| `tests.sh` | Runs the tests at 12 rounds, in about two minutes. Its output is `tests.out` |

The tests include controls, in which checks are switched off so that a cheat should pass. The sources list the cheats and the masks of checks. In the block on a bad proof, the proof is first dropped and then forced into a batch, and `[a b: c]` means that the checks in the mask `a` are off, the aggregator lies in mode `b`, and the validator returns `c`. It returns 1 to accept, and never does so when `a` is 0. In the last block, all wallets and the aggregator use a hash altered in one place, such as a capacity bit, a role byte or a link of the chain, which only one class of constraints detects.

[The prototype of oracle-free merging](../../oracle-free-merging/) has a second row proof, which makes the same checks. It takes any relation, has ports, asks SHA-256 for its challenges and lays out its hashes for a merge proof's slot. This one has the formats of Section A, and weights in the form that the aggregator folds.

A batch has 32 to 4,096 places, a power of two. The paths come from the seed on the command line, and the seed key and fresh bytes from the system; `reuse.c` fixes them. Nothing runs in constant time.
