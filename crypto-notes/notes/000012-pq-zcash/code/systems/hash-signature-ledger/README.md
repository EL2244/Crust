# An executable model of the pruned ledger

This is the ledger of [A pruned shielded ledger from hashes, signatures and proofs](../../../notes/systems/hash-signature-ledger.md), at toy sizes and with ideal signatures and proofs. Every check and every hash input has a name and can be switched off, which gives a *mutant*. The scripts attack the full model, and then attack the mutants to see what each rule is for. Section 8 of that page and Part 5 of [its supplement](../../../notes/systems/hash-signature-ledger-games.md) discuss the results.

The scripts need Python 3 and no packages. `sh run.sh` writes every `.out` file, and shows the arguments for each. The code says *cell* for a group of actions and *form* for a version of a transaction.

| Script | What it does |
|-|-|
| `model.py` | Defines the two statements, the validator (full and pruned), the device and the host. |
| `monitor.py` | Raises an alarm when supply integrity, the uniqueness of published words, spend authority or spendability fails. |
| `attacks.py` | Runs scripted attacks, each of which fails on the full model and wins on the mutants that it names. It also shows some behavior that the rules allow. |
| `search.py` | Makes random malicious plays, on the full model and on each mutant. This is a weak search, and it misses some mutants that a scripted attack defeats. In `search_power.out`, `None` marks a mutant on which no play won, and the last two mutants turn off several switches at once. |
| `breaks.py` | Plants collisions and zeros in the model's hash, and compares the alarms with the tags that Appendix A lists for each claim. |
| `exact.py`, `epoch_rules.py` | Enumerate small cases of rings, second spends, the life of a version and the size of the validator's state. |
| `privacy.py` | Compares the table of what is shown and what opens with a computed closure. It also checks that paired plays give the same distribution of views over all orders of their actions, skipping pairs with more than 150 orders. |
| `privacy_controls.py` | Removes a hash input or a condition, to see whether the privacy checks notice. |
| `hop_order.py` | Checks, on random plays, the order in which the proof of Theorem 7 replaces pseudorandom functions. |
| `views.py` | Checks the claims that mention only public words, and that the pool stays solvent without the uniqueness rules. |
