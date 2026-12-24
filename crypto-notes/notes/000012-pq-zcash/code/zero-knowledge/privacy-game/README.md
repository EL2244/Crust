# A symbolic model of the privacy game

These programs play [the privacy game](../../../notes/zero-knowledge/privacy-game.md) against toy models of the recursive and logged designs, and search for plays that tell its two sides apart. The logged model has options for that design's second stage and for the flat design, which it extends. Appendix B of the game's page reports the results.

Hashes, proofs and ciphertexts are formal terms. A play is `won` if the two sides' views are not statically equivalent, which means that some test of equality holds in one and not in the other. Otherwise it is `same`, or `refused` if it breaks a clause.

Payments have at most three slots, epochs are a few blocks long and values are small. Small visible choices, such as the order of slots, are enumerated. Beyond those the model has no probabilities, and it has no algebra, time, real proofs, quantum computation, or byte sizes beyond a length class. So a win is a distinguisher of the model, and no win is only weak evidence.

## Running

Use Python 3, with no packages, from this folder.

| Command | Output | What it does |
|-|-|-|
| `python3 attack_recursive.py recursive:Recursive "{}" cases` | `recursive.out` | Scripted plays against the recursive design with opaque memos. A line starts with `ok` if the outcome is the expected one |
| `python3 attack_recursive.py recursive_memos:RecursiveMemos "{}" cases` | `recursive_memos.out` | The same, with memos in band |
| `python3 attack_logged.py logged:Logged "{}" cases` | `logged.out` | The same, for the logged and flat designs |
| `bash searches.sh menus` | `menus.out` | Searches against the plain wallets, under their added clauses |
| `bash searches.sh plants` | `plants.out` | One search for each fault in the lists `PLANTS` |
| `bash searches.sh slack` | `slack.out` | The same, for the faults in the lists `SLACK` |
| `python3 aimed.py recursive; python3 aimed.py logged` | `aimed.out` | Scripted plays for the faults that these searches miss |
| `python3 tally.py` | `tally.out` | Adds up the three searches into the table in Appendix B |
| `python3 levels.py` | `levels.out` | The recursive design's winning plays again, at the game's lowest level, with the switches U, D and N (uploads, delegation and notes, under *Levels* on the game's page) off |
| `python3 hear.py` | `hear.out` | Checks that a wallet accepts the sync service's answers on closed epochs |
| `python3 sym.py` | | A self-test |

The top of `driver.py` lists the other search commands.

## Reading the output

A pair `x | y` is side 0 and side 1. The notes A, B and R are old, Y is young, g was given by the attacker, and `nU.J` is slot J of payment U.

**Menus.** A menu is a set of moves, and a search tries every sequence of them to a given depth. A sequence is `void` if it names something that does not exist. A branch is skipped once its enumerated choices give more than 40 states, which the output reports as `classes over cap`. That happens in two searches, both with the menu `twin` on the logged design.

**Planted faults.** A search for a fault stops at the first win or at a time limit, so the plays and counts vary between runs. For many faults, `HINT` names the menu to try first. The game's page counts ten faults that the searches do not catch. One is `void_seed_0` in `plants.out`, and the other nine are in `slack.out`. A scripted play wins against `void_seed_0` only with the game's clause of equal $n$ deleted. Seven of the nine drop one secret from a computation that holds others; with those removed as well, a play wins against each. In one of the remaining two an approval is not bound to its message; in the other a wallet tries all its KEM keys. Both leak under [the logged design's own model](../../systems/logged-design/privacy-model), whose attacker is stronger. `aimed_kept.txt` gives a reason for every search that comes up empty.

The name `mk_no_nk` means a different fault in each design. In the logged design it derives nullifiers from the public `pk` in place of the secret `nk`, and is caught, as is its counterpart `mk_no_key` in the recursive design. In the recursive design it drops `nk` but keeps the owner's other key `ak`, and is not caught.

**Options.** The second argument is a dictionary. `extra` lists the added clauses, `minus` deletes some, and `p` configures the design.

| Option | Meaning |
|-|-|
| `weak` | Weakens the clauses `acct`, `payer` and `ground`, and so allows the attacker more plays. A plan may break them, provided that what is shown fails on both sides. Every stored search on the recursive design sets it |
| Recursive: `exp: 'far'`, or `plain` with memos | The plain wallet |
| Recursive: `svc`, `K`, `C` | A sync service, the bound on the inputs' summed ages, and the actions in a group |
| Recursive with memos: `exact` | Follows the specification more closely; for example, an opening shows its position |
| Logged: `P`, `W`, `mg`, `flat` | The plain wallet, memos in band, the second stage (merging), and the flat design |

**Clauses.** The plain wallets' clauses are defined in Sections II.3, II.5, III.3, III.5 and III.9 of [the proofs](../../../notes/zero-knowledge/privacy-game-proofs.md), and have these names in the code. The other names in the scripted plays belong to the specified wallets, or to heights that are not shifted.

| Clause | Recursive | Logged and flat |
|-|-|-|
| One owner | `acct`, or `payer` with memos | `O` |
| Shared keys | `keys` | `K` |
| Ground; Age | `ground`; `age` | |
| Floor; Same anchor; Long window | | `C`; `B`; `E` |
| Year 40; Text | | `T`; `X` |
| Fit; Count (flat only) | | `Fit`; `Jn` |

The stored searches never reach the limits behind `T`, `X` and `Fit`, which appear only in scripted plays. The flat model makes a fresh proof at each Redo, so its searches also impose `V`, under which both sides name the same seen version.

Appendix C of the game's page also counts a clause for an approval's date and one for its fee cap. For the recursive design, their plays are `emax` in `recursive.out` and `fee` in `recursive_memos.out`. For the logged design, both clauses are parts of `Y`, and the plays are `planned earlier` and `f over the cap` in `logged.out`.

## Files

| File | Contents |
|-|-|
| `sym.py` | Terms, ideal primitives and static equivalence |
| `game.py` | The challenger, with its book of notes and owners for each side |
| `moves.py` | Names, plans and random queries that the designs share |
| `extension.py` | Added clauses, more attacker moves, and the comparison of the two views |
| `recursive.py`, `recursive_memos.py` | The recursive design, with opaque memos and with memos in band |
| `logged.py` | The logged and flat designs |
| `attack_recursive.py`, `attack_logged.py` | The attacker's menus and random moves |
| `driver.py` | The search engine |
