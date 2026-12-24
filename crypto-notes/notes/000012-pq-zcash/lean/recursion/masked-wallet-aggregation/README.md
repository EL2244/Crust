# The masked seal: instances and checks on the statements

The theorems on [the masked seal](../../../notes/recursion/masked-wallet-aggregation.md) are in [the recursive ledger's folder](../../shared/recursive-ledger/): `Vs.safeX` and `FTwoLanes.FinSeal` for soundness, and `hideZ` and `hideK` for hiding. In names and comments there, a *pin* is a sample, a *client* is a slot and a *coin* is a challenge. The last three theorems hold for circuit files that pass the check `okX`, which also supplies the hypothesis of the first. No instance of `okX` is proved, so all four apply to our files through [a compiled run](../../../code/recursion/masked-wallet-aggregation/circuit/release.out).

This folder has the parts that the kernel checks. The tests of the seal's levels within `okX` pass on the table of formats. The hypothesis of `Vs.safeX`, and those of the lemma under `hideZ`, hold for a small program at the seal's parameters. The definitions also have content.

**The formats** (FormatTable.lean, FormatInstances.lean). The table holds the 19 formats with their advice, as [lean_table.py](../../../code/recursion/masked-wallet-aggregation/lean_table.py) prints them. The program `small` has one Keccak-f call, one product and two constraints.

| Theorem | What it says |
|-|-|
| `levels_pass` | All 70 levels pass the parameter tests of the check, with a margin of 4 bits, and the table of level 0 has room for masks and data |
| `good`, `sound` | With `small` in the slots, each format meets the hypothesis of `Vs.safeX`, so every round errs with probability at most $2^{-132}$ |
| `witness`, `no_witness` | Some statements have a witness, and others have none |
| `accept_all_fails` | A verifier that accepts everything is not round-by-round sound for this relation |

**The prover** (ProverMeaning.lean, RankTestsPass.lean, ReleasedRun.lean). `hideZ` compares two distributions on released views. It would also hold for a prover that never releases, or that sends words which the verifier refuses.

| Theorem | What it says |
|-|-|
| `allM_front` | At any samples of step 0, the verifier of `Vs.safeX` draws the first challenges and then runs `front`, which is steps 1 to 7, as `checks` does. The theorem does not compare what follows |
| `complete` | On a witness, every released view passes `checks`: the claim, the last values and the folded columns agree with the row $g$ |
| `released`, `released_files` | For any table, some strategy leads the prover or the simulator to release, even under the stricter test of `hideK`. The first assumes the sizes of a format and that the pads suffice. The second assumes `okX`, `form` and one of the layouts of a unit |

**Hiding at the parameters** (HidingInstances.lean). `hides` is zero knowledge for `small` in each format, with a witness and a view of positive probability. It follows from `Vs.zk`, the lemma under `hideZ`. `hideK_256` keeps the hypothesis `okX` and satisfies those of `hideK` on masses, for chaining values of 256 bits and pieces that each determine eight symbols. In each format of the table, `masks` supplies the balanced map from answers to masks that `hideK` assumes, and bounds by $2^{31}$ the calls of an attempt. `hideK_number` evaluates the bound.

**The games** (GamePins.lean). In the game of `FinSeal`, `one_call` shows that an event which one call brings about with probability $p$ has no bound below $p$, and `budget` that a program may use its whole budget. `tabU_iff` says that a group's anchors are those of index at most its bound. `bd_admits` and `leak_loses` show that the game of `hideK` admits all its calls, and that a view which shows the request loses.

**A run on files.** FileChecks.lean reads circuit files from standard input. It prints their digest, the tests `plcB` and `form`, and whether their formats are those of the table. [FileChecks.out](FileChecks.out) is for the files that [`circuit/real.sh`](../../../code/recursion/masked-wallet-aggregation/circuit/) builds. From the folder `lean`:

    python3 build.py --exe recursion/masked-wallet-aggregation/FileChecks.lean < IMAGE

Completeness of steps 8 and 9 is argued on paper and tested.
