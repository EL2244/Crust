# Timings of the recursive design

`run.sh` times [the design's prover](../../shared/recursive-proof/) for [the page on proving times](../../../notes/systems/build-timings.md). `sh run.sh seeded` writes `seeded.out` for the 81 kB variant, `cube-root` is the 128 kB variant, and `johnson` and `unique` are the other two of [the coding page](../../../notes/short-proofs/self-verifying-proof-coding.md). A second argument `avx2` builds without AVX-512 and GFNI. Each run needs one idle core, up to 3 GB of memory, and 10 to 40 minutes.

The program is [`timings.rs`](../../shared/recursive-proof/circuits/src/bin/timings.rs). Its payment has two inputs, a payee, change and one signature, under a made-up anchor. Times are in seconds.

| Lines | What they give |
|-|-|
| `start from the circuit files` | Loading and compiling all sixteen circuits, and hashing them to the registry key |
| `start` | A new process that loads the stored matrices and proves one payment |
| `before approval` to `verify block` | Medians of six or seven runs in a warm process that keeps the memory it frees. A step includes its own final check, and for `pay` the history proof |
| `lookups` | Notes that are 0, 1, 10, 40 and 80 years old, with 300 words in each epoch's tree. Medians of three |
| `pay` to `imp` | The median step of each circuit, in three runs of the ledger's test scenario |
| `payments` | From separate payments to one block proof through the wide circuits, with a lift. The best of three |
| `validating` | Parsing a block, the consensus rules, the proof's statement, the header's root and the new state. One run, after 1,000 blocks of mints alone |
| `groups` and below | From [`wallets.rs`](../../shared/recursive-proof/circuits/src/bin/wallets.rs), single runs: shared accounts, longer bundles, a reorganization, and notes older than one history proof can cover |

Signing and the assembly of Merkle paths and lookups are not timed. `timings DIR payment AGE` fixes all the draws and prints digests of its proofs, so that builds for different processors can be compared.
