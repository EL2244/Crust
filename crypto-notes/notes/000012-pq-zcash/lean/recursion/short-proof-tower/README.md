# A short tower of hash-based proofs

`TowerStatements.lean` gathers the Lean theorems described in Section 8 of [A short tower of hash-based proofs](../../../notes/recursion/short-proof-tower.md), and prints their axioms. Their proofs are imported from `lean/shared`. They bound the probability that an accepted proof fails to *decode*, that is, to yield its lower proofs or its witness from the log of hash calls.

| Theorem | What it says |
| --- | --- |
| `FTwoLanes.Fin` | The top, the batch and the wallet proofs each decode, except with a stated probability, when that level's primitive is ideal. The top also has a bound on the record of the compressed oracle. |
| `FinC` | The top's classical bound also holds when its hash is built from an ideal cipher. The log then holds chosen values in those places of a cell that no call returns. |
| `FinQ` | Against quantum queries to a random function, a top that is accepted at the end of the run decodes from the record of the compressed oracle, except with a stated probability. |
| `child_fin` | The history proof decodes, with round error $2^{-140}$, given three tests of its own, of which two read no file and are proved (`okAll_chid`, `omOk_true`). Only the calls with its tag are ideal, and the table is valid if eight on/off words of the statement are 0 or 1. The proof uses `mca_hcChild`, the correlated agreement of its codes, which is also the hypothesis of `list33`, that at most 33 tables are near one commitment. |
| `wins` | Suppose that a classical program on the three real hashes outputs a block that passes, with a listed item for which no witness is decoded. Then one of its three logs, which include the validators' calls, fails to decode. |
| `FinYBase` | The probability of that is at most the sum of the three levels' bounds, given the hypothesis `IH` at each level. The budget includes the validators' calls and is at most $2^{130}$. The extractors are any that return what decodes, at bounded length (`Finds` and `Small` in `TowerBytes/AttackerEveryAdvice.lean`). |

The theorems on the top, the batch and the wallet proofs hold for all circuit files that pass a mechanical check, `okBase`. That check is their hypothesis. It says nothing about what the wallet proofs' circuits mean. Our files pass it, and the history proof's three tests, in [a run of the compiled code](../../../code/systems/proof-tower-machine-checks/test.out), as parts of `imageBase`. The run is outside the kernel, so a use of the theorems on those files trusts Lean's compiler and runtime.

`IH` says that a real log fails to decode no more often than the log of some program with the same budget in the ideal world. It is a knowledge assumption about one program's log, different from the heuristic of Section 5, and it is false for a program that replays proofs or hashes privately. Of the theorems in the table, only `FinYBase` uses it.

The extractors have no time bound. The statements use layouts of their own, and do not cover the page's boxes, hiding or completeness.

Two files restate consequences of the definitions under these theorems in plainer terms, so that a definition that lost one of them would fail to compile.

- `PlainGames.lean` has the three steps of `FTwoLanes.Fin` as games (`top_game`, `batch_game`, `wallet_game`): a program outputs a proof, the check on bytes runs on the same primitive, and the program wins if the check accepts and the log does not decode. `FinQ_real` is `FinQ` for acceptance under a uniformly random function. `claim_items`, `got_decodes`, `history_table`, `cel_item` and `wins_of` say what a list claims, what is decoded, and which blocks win.
- `OracleGames.lean` shows that a program may spend its whole budget (`Rare.list`), that an event which one call forces is not rare (`rare_one`), and that `IH` can hold (`ih_ideal`) and can fail (`ih_fails`).

In the Lean sources, an *image* is a set of circuit files, a *leaf* is a wallet proof, and the *child* is the history proof.
