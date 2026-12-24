# Finite models of debts and fresh rows

These two programs search small cases of [Signing after proving, with recursive proofs that carry debts](../../../notes/keys/deferred-authorization-debts.md). Hashes are symbolic terms and proofs are ideal, so neither program models a probability. They need only Python's standard library. [`hosts/`](hosts/) tests the rule Fresh with real lattice rows, and [`prototype/`](prototype/) has the circuits and the timings.

## Can a thief lose a debt?

`debts.py` gives an attacker every export and some members' keys. It applies a model of the steps until nothing new can be derived, and asks whether Check would then accept an unapproved spend. It does this in 197 small worlds, each with at most two groups, three members in an account and two approvals. Bundles of debts have bounded depth, and the search is pruned.

| Command | Output | What it does |
|-|-|-|
| `python3 debts.py base` | `debts_base.out` | Runs every world. None has a theft, and all 68 approved payments are accepted. |
| `python3 debts.py mut` | `debts_mut.out` | Turns off the listed checks in turn, and prints the first world with a theft. Only `need` (a seat counts only while the countdown is positive) gives none, and [`debts_kept.txt`](debts_kept.txt) says why. |
| `python3 debts.py one` | `debts_one.out` | Counts pairs of different replies under the same one-time key, and runs one world of two groups without the check on the range or on the message. |

The model does not distinguish `ver` from `blk`, or `r_see` from `ra_dead`, so each pair is one test under two names.

## Does the pattern of rows show the signer?

`python3 fresh_rows.py 7` compares what the mempool and an outside payer see for six kinds of account, over sequences of up to 7 wallet operations such as saving, reloading and releasing. Its output is `fresh_rows.out`. Each line gives a variant, the number of sequences tried, and the first that told two kinds apart, if any did.

Under the rule Fresh of Section 5 (`base`), no sequence tells them apart. Nine variants change one clause of the rule or make the randomness repeat, and all but `spend` show a difference. The model leaves out early proofs, and sets aside runs in which the account with a spare member lacks a reply that it needs, as can happen when a member is replaced. Section 5 lists both among the remaining leaks.

## With real rows

[`hosts/`](hosts) runs the rule Fresh with lattice rows, ideal proofs of the moves and early proofs.
