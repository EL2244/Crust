# One signer's proof per payment: finite models

[The prototype](prototype/) has a folder of its own. Here are four small exhaustive searches for [the page of that name](../../../notes/signing/signer-proof-payments.md). Two look for thefts that the link circuit's rules would allow. Two ask whether repeated versions of a payment show what kind of account made it. Hashes and key proofs are ideal symbols throughout, and the models never move a proof to a later anchor and have no transparent outputs.

Each script runs with `python3` and no arguments, and `NAME.out` is the output of `NAME.py`. The code calls a key proof a *row*, a version a *form*, a seat a *place* and a group a *cell*.

`values.py` is arithmetic only. It evaluates the terms of Proposition 3 and Theorem 2, and counts the slots that a longer key proof would leave in the merger and the link.

The device's firmware and its measurements are in [the folder on key blinding](../../keys/hash-key-blinding/device/).

## Theft

Both scripts print triples (worlds searched, payments accepted, thefts), first for the intact rules and then with one rule weakened at a time.

- `theft_steps.py` runs the link step by step, with one key proof per step so that tallies must be resumed. It finds no theft in 98 worlds, and finds thefts under each of seven weakened rules.
- `theft_rules.py` applies the link's rules against hosts that hold every opening. It tries devices that sign only whole payments (946 worlds) and devices that sign any range of groups (1,810), and finds no theft with either. Every weakened rule allows one, though dropping the rule on ranges matters only for the second kind of device. The case `underived` lets the attacker sign for a seat whose key no honest party derived, and its thefts vanish once that seat is counted as corrupt.

`theft_steps.py` ends with two side calculations. The first is the window of 33 to 40 blocks in which an early link serves. The second checks that two steps have equal seeds $E_r(\mathrm{in})\oplus E_w(\mathrm{in})$ exactly when they have equal $r$ and input. This never fails if $w$ repeats whenever those two do. It fails in the 336 cases where they repeat under another $w$, which is why the hiding game of Section 5 excludes them.

## Repeats

`repeat_patterns.py [MODE ...]` lists the patterns of equal statement, object and key proof that can occur among two or three versions, for each of eight kinds of account. A line with `only` gives a pattern that some kinds cannot show, the kinds that can, and a list of moves that reaches it. Equal sets of patterns say nothing about their probabilities.

| Mode | What can happen to the host | Result |
|-|-|-|
| `ramA`, `ramAW`, `ramPA`, `ramAU` | The plan file is rolled back, and the cache of links is kept or lost | All kinds have the same patterns |
| `imageAW` | A memory image can also be restored | The kinds differ at three versions |
| `imagePO` | The same, with a cache that drops a link on use | They differ at two |
| `jointW` | File and cache always go back together, as if links were stored on disk | They differ at two |
| `ramWX` | The file is rolled back, and the host's generator is stuck | They differ at two |

The script's header explains the letters and the kinds of account.

`repeat_events.py [KIND OPTION FORMS]` is stricter. It runs a single device and a shared account through the same events, and prints the shortest list of events that tells them apart. With the page's rule for dummies (`list`) and two versions there is none under disk rollback (`x`), but there is one with memory images (`ram`) or a software update (`upd`). The kinds `drawS`, `drawT` and `drawP` are variants whose dummies use fresh randomness.
