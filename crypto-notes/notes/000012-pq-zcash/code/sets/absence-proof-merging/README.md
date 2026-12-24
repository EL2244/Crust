# Absence proofs that a keyless service can extend and merge

The circuits, small models and a cost count for [the page of the same name](../../../notes/sets/absence-proof-merging.md).

## Circuits

`circuits.sh DIR` builds [the recursive design's code](../../shared/recursive-proof/) with Serve, Join and Derive substituted for `hv`, `up` and `bd`, and the outputs still use those three names. (The Lean rules call Derive `dv`.) The relations, in the form Lean prints, are in `parts.tar.xz`, and `ledger/src/join.rs` there produces their witnesses. The script records the circuits' sizes in `circuits.out` and the time of each step on a single core in `times.out`. It also runs a chain with real proofs. If `lean` is passed as a second argument, Lean also tests the circuit files and checks every block of the chain, with the results in `chain.out`.

Also written by `circuits.sh`, `faults.out` lists false Serve, Join and Derive steps on the real circuits, along with six true steps as controls. Each line records how many constraints the step violates and whether the prover halts. It also records the verifier's verdict on the proof the prover produces when forced to continue.

## Models and counts

Hashes are symbolic, so they never collide. The scripts need only Python. Run them with `PYTHONHASHSEED=0` to reproduce the `.out` files.

| Command | What it does |
| --- | --- |
| `closure.py 4 3`, then `closure.py 4 4 fo.ax` | Derives everything that the step relations allow on small terms, with all checks and then with each dropped in turn |
| `leaf_walk.py 300000` | Makes random malicious moves on caches, again with each check dropped in turn |
| `two_world_leak.py` | Compares what services see of two wallets that differ in one note, with the files kept, lost, rolled back or cloned |
| `window_walk.py` | Walks at random through the window rules, with each rule dropped in turn, and with a loss while a payment is in flight |
| `window_loss_walk.py` | Walks through the window rules and carries on after a loss |
| `costs.py` | Counts the steps and bytes of Section 6 and Appendices A and B, with private reads priced by [the channel wallet's model](../../wallets/file-keeping-wallet/) |
| `sessions.py` | Counts the same for split ranges, older bases and a roster read in the clear, and evaluates the guessing term of Theorem 3 |

In the first two, a "win" is a false claim that a note is unspent. There is none with all checks in place (the lines marked `none`). Terms are small and chains are short, so a few checks can be dropped without a win at these sizes.

The page's 7–12% is the last count on the `loss`, `rollback` and `clone` lines of `two_world_leak.out`. Its counts of double payments are the `dbl` entries of `window_loss_walk.out`, where `solo` means one payment in flight, `now` no window, and `unl` picks that prefer unlisted notes.

In the scripts, a *word* is a listed value, a *form* is a version of a payment, an *act* is a debt to be paid, and a *table* is a roster.
