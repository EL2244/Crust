# The wallet games, played

This code goes with Appendices B and D of [the recursive design in full](../../../../notes/systems/recursive-design-specification.md). It plays the nine wallet games on the wallet program. Both are the Lean definitions in [the ledger's folder](../../../../lean/shared/recursive-ledger/), compiled: the games' `step`, the net `netW` and the program `linkK`, at settings for which `startOk` and `stdOk` hold, as `std_run` asks. The history proof has 1,024 reads. Proofs and the shielded pool's signatures are ideal, as in the games. BLAKE3, TurboSHAKE's permutation, SHA-256 and SLH-DSA are computed. The KEM is the stand-in of `StandardPrimitives.lean`, which has the lengths of ML-KEM-1024, decrypts correctly (`kem_ok`) and hides nothing.

`bash run.sh ../../../../lean` prints `plays.out`, once Mathlib is fetched as in [the Lean instructions](../../../../lean/README.md). It takes about an hour on six cores.

| File | Content |
|-|-|
| `build.py` | Compiles the modules. With `CallCache.lean`, it caches some pure functions by their inputs |
| `Table.lean` | The settings, an honest miner, the coalition's own hosts and its common sequences of moves |
| `Plays.lean` | Scripted plays |
| `Clash.lean` | The list of calls that `std_run` names, computed on a play, and a count of the events that make a clash |
| `Main.lean` | Faults, bad wallets, two attacks that edit a plan, and random plays |

Each line of the output names a play, the games flagged, and the number of approved transactions on the best chain.

| Section | Result |
|-|-|
| Scripted plays | No flag in 29 plays, with either sync engine |
| Faults | Each of 39 single faults in the host or the device is flagged in the game named |
| Bad wallets | Eight wallets that misbehave raise no flag |
| Approvals and payments | One debt is paid twice in six plays, two approvals make one payment, and change lands on an invoiced address, all with no flag. ONCE is flagged once the rule on repeats reads the screen |
| Lost plays | The program loses LIVE and QUIET in one play each |
| Random plays | No flag in 60 plays of 60 steps on two hosts, with forks, clones, restores, drops, refusals and malicious approvals |
| The list of `std_run` | No clash on the 23 plays of up to 125 moves, or on the 17 scripted ones among them with the streaming engine. The lists have 1,783 to 2,795 calls. With values cut to 16 bits, the same count finds collisions |

No play fills a block, crosses an epoch or upgrades the chain.
