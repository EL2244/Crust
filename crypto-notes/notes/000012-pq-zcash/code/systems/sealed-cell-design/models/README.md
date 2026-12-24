# Models of the node, wallet and relay rules

These programs run the rules of [the sealed-cell design](../../../../notes/systems/sealed-cell-design.md) on idealized chains and networks, with no cryptography. Their rates depend on the distributions that each program's header states, so they compare rules and are not forecasts. `sh run.sh` rewrites all outputs, and needs Rust and Python 3 with numpy and scipy.

| Program | What it runs | Output |
|-|-|-|
| `wallet` | Build, Release and rules W1 to W3 of A.7. `worlds` plays random histories with forks, restored, cloned, rolled-back and lying hosts, and after each approval searches for a chain that breaks a claim of F.2. `clauses` switches off one clause at a time. `retries` measures how often a retry pays twice (F.3) | `wallet_worlds.out`, `wallet_clauses.out`, `wallet_retries.out` |
| `relay` | Rules R1 to R7 of A.9 on fifteen nodes, under parked transactions, paid floods, reorganizations and lost logs (F.9, F.10), and the order of ties in a template (F.7) | `relay.out` |
| `fork_choice.py` | A pruned node under three rules for choosing a fork, against miners who withhold bodies (E.7, E.8) | `fork_choice.out` |
| `release_timing.py` | The law of the lag from anchor to mining block for prompt, post-dated, retried and joint payments, and its distance from a prompt payment's (C.8, F.3) | `release_timing.out` |

The wallet model has one mask for each transaction, so no joint transactions, and no fee exponent, bumps or delays. The relay model has no bandwidth, deadlines or transparent items, its fetches end within a second, and all nodes see a new tip at once.
