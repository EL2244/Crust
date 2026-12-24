# Sums and small tests for the tower design

These scripts go with [the tower design end to end](../../../notes/systems/tower-design-end-to-end.md). Run each with `python3 NAME.py`; `NAME.out` is its output. Only `sums.py` needs a package, mpmath.

- `sums.py` evaluates the table of Section 7, whose terms come from ideal models, and compares the sum for inflation with a birthday search. It also computes the round errors of the wallet and history proofs (Lemma 1), the loss when a chain accepts five sets of circuits (Proposition 2), the signer's term and the distance to the simulator of Section 6.
- `time_charged.py` repeats that comparison with the reductions' time charged, at guessed prices for a hash call, and gives the bits of rows 1, 4 and 5 so charged.
- `records.py` tries every second spend on short chains with small epochs (Lemma 4). None passes, and each of three weakened rules lets some pass.
- `written_points.py` is a toy of Lemma 9 with short digests. A verifier on a new statement meets a point that the simulator wrote only after an event that the bound counts. Two controls show that the test can fail.

## Tests on the ledger's model

`ledger-model/` extends the model in [`../hash-signature-ledger`](../hash-signature-ledger/), which has ideal primitives and toy sizes. `sh run.sh` writes all the outputs. The code calls a group of actions a *cell*, a version of a transaction a *form*, an approval a *press* and a distribution a *law*.

`joins.py` has four modes. Three take random walks with malicious moves, while monitors raise an alarm if a guarantee fails. Each also runs with weakened rules, which do raise alarms.

- `anchors` gives each group its own anchor (Lemma 3). Two families of alarms are not counted: `prune.*`, on pruning, and `use.*`, on liveness and on two guarantees of accounting (value in groups that no device saw, and the net value that leaves honest accounts).
- `mints` adds mints (Lemma 5). It leaves out the same alarms and two more, `supply.made` and `supply.pool`, which know only notes made by transactions and so would fire on honest mints. It does check that the pool covers all credited notes, minted ones included.
- `authority` checks approvals with V1, V4, V7, V8, N3, N4 and N6 switched off (Lemma 7).
- `attacks` replays the model's attacks on weakened rules, and asks which of them a monitor can see without witnesses. It sees 106 of 118, and the output lists the other twelve.

`mixed_pairs.py` plays both sides of the privacy game and compares the distributions of the two views. The adversary may mix groups across releases (Lemma 10(b)), but does so in only a few of the plays that are compared. The distributions agree in all 51 comparisons under the full rules. Ten of these have more than one possible view. They also agree in all 45 (six with more than one view) with `WEAK=1`, where mining checks no path, history, nonce, range or id; this mode tests that privacy does not rely on those rules. As a control, also with `WEAK=1`, the script drops each of seven conditions of the game, and six of the seven let some pair be told apart.
