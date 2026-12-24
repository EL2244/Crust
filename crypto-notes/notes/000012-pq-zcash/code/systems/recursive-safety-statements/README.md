# Counterexamples for the safety statements

These scripts show why some of the conventions in [the recursive design's safety statements](../../../notes/systems/recursive-safety-statements.md) are needed. They illustrate the conventions, and do not test the theorems. Run each with `python3`; the `.out` file beside it is its output.

`traces.py` has ten traces. Each drops one convention or rule and prints what then goes wrong. The hash is a lazily sampled table, signatures are plain labels, and a transaction has one group of actions. `clean True` means that no two hash calls collided.

| Line | What is dropped | What goes wrong |
|-|-|-|
| 1 | N4, the test on recorded words | A note is spent twice, and a pool of 5 credits 10. |
| 2 | Witnesses are at the chain's own anchors (C4) | A note from an invented chain is spent, and a pool of 5 credits 95. |
| 3 | A cache is the output of a derivation (C4) | An invented cache calls a spent note unspent, and a pool of 5 credits 10. |
| 4 | Every pair lies in a group (C2) | An unproved pair records the word 0, after which a recorded nullifier passes as absent. |
| 5 | A digest hashes all items (C2) | A tree that is too shallow ignores two of four items. |
| 6 | Trees have their own tags, and paths their exact depth (C2) | One member of a 2-of-3 account fills two seats. |
| 7 | A step of the cycle mode keeps the message and account of its tally (Z3) | A finished count is moved to a victim's account. |
| 8 | A quorum counts seats (C8) | Two signatures from one seat meet a threshold of 2. |
| 9 | A device enrolls under the roster's label (C8) | One device enrolls at two seats. |
| 10 | A nullifier is named with its epoch (C3) | A collision planted at an unnamed epoch is not among the listed calls. |

`wrap.py` finds the least number of actions at which a transaction's 64-bit running sum can wrap, which is 8,783, and shows that a transaction of that size fits the cycle's caps on groups, leaves and bytes.
