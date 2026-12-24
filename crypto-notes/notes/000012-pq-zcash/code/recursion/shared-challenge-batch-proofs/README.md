# Code for batching with shared challenges

These programs go with [Many wallets, one proof](../../../notes/recursion/shared-challenge-batch-proofs.md). In them, "pin" is the polynomial-multiplier test and a "client" is a wallet.

- `params.py` computes the error of each round, the verifier's hash calls, the sizes of proof and upload, the effect of defectors and flooding, the cost without the multiplier test, and the batch sizes at which batching breaks even. Its output is `params.out`.
- `dropouts.py` computes what wallets that fall silent at step 8 cost, with the retry and with a full rerun, and evaluates the bounds of Sections D.2 and E.3 for many sessions. Its output is `dropouts.out`.
- `times.py` takes the medians of the timed runs. Its output is `times.out`.
- `prover/` is a prototype of the wallet, aggregator and verifier in Rust. It proves a ternary Merkle path, with full or seeded multipliers, groups and the retry. It needs AVX-512 and carry-less multiplication, and takes its field and hash modules from `../../shared/blake3-proof`.

## Running the prototype

In `prover/`, `sh calls.sh` counts accepted slots, hash calls and bytes at eight settings, and `sh times.sh` times seven on one core. A run with 128 wallets takes about two minutes and 12 GB of memory, and the run with 256 takes 16 GB. `calls.out` holds the counts, and `runs.out` two or three runs of each timing. `cargo test --release` runs the tests. Adding `-- --ignored --nocapture` counts failures of the span test over a million pairs of challenges, and `span.out` holds the line that it prints. For one setting, run

```
cargo run --release -- d3 d4 t caps e g kap t2 e2 n groups s defectors defect_step seeded shuffle seed
```

| Arguments | Meaning |
|-|-|
| `d3`, `d4`, `kap` | $\log_2$ of $d_3$, $d_4$ and $\kappa$ |
| `t`, `caps`, `e`, `g` | $t$, $`n_{\mathrm{c}}`$, $e$ and $`\mathsf{g}_*`$ |
| `t2`, `e2` | $t'$ and $e'$ |
| `n`, `groups`, `s` | $n$, $G$ and $s$ |
| `defectors`, `defect_step` | How many wallets fall silent, and from which step |
| `seeded`, `shuffle` | 1 for seeded multipliers; 1 for random groups |
| `seed` | A number from which the wallets' test seeds are made |

It prints the accepted slots, the verifier's hash calls and the bytes uploaded. Times and peak memory go to stderr, and the times are CPU time summed over threads. The wallet builds its leaves with rayon, so set `RAYON_NUM_THREADS=1` to run on one core.

## What the prototype leaves out

All parties run in one process, and nothing is constant-time. Wallets use seeded randomness and 512 bits of salt per leaf, so Theorem 4 does not apply. The caller must choose `s`, `t` and `t2` to meet the soundness bounds, and must ask for groups of one when the multipliers are seeded. Two tests check that parts of the aggregator's view have full rank as the masks vary, but only for one witness.
