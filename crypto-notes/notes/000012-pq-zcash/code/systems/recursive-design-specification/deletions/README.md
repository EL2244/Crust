# The recursive design: is every rule needed?

These tests go with §19 of [the recursive design in full](../../../../notes/systems/recursive-design-specification.md). Each switches off one check at a time, and shows an attack or a bad request that the check had stopped.

Three of the programs run on [the ledger's Lean definitions](../../../../lean/shared/recursive-ledger/). In [the Lean folder](../../../../lean/), `python3 runs.py HistoryChecks AttackTraces-all SpreadTest-3-1 SpreadTest-3-2` runs them and compares the outputs.

| Program | Output | What it does |
|-|-|-|
| [`AttackTraces.lean`](../../../../lean/shared/recursive-ledger/AttackTraces.lean) | [Traces](../../../../lean/runs/AttackTraces-all.out) | Plays 157 attacks on a small ledger with a toy hash and the simpler history slot `hGap`, with the two-word window on and off. A line gives the check that refuses the attack, then the result with the named checks off. The further lines marked `named` are attacks that the rules allow. [`AttackTracesKernel.lean`](../../../../lean/shared/recursive-ledger/AttackTracesKernel.lean) proves the 157 verdicts with the two-word window off |
| [`HistoryChecks.lean`](../../../../lean/shared/recursive-ledger/HistoryChecks.lean) | [History](../../../../lean/runs/HistoryChecks.out) | Builds three epoch trees with the real hashes, one of which holds a note's nullifier. For each label of the history check (§13), it gives evidence for that note, and lists the checks that the evidence fails. The list is that label alone |
| [`SpreadTest.lean`](../../../../lean/shared/recursive-ledger/SpreadTest.lean) | [One group](../../../../lean/runs/SpreadTest-3-1.out), [two](../../../../lean/runs/SpreadTest-3-2.out) | Searches all bundles of one group, or of two, for a spend from a 3-of-4 account by two of its keys, with $r = 2$. The second line leaves out [59] to [64], [sLo] and [sHi] in turn |

In these outputs, `slot k` is the check [k], and the specification's *Names in Lean and tags* translates the other names.

The fourth program is here. `python3 device_checks.py` prints `device_checks.out`, in about a minute, and needs what [the wallet shell](../../../shared/device-shell/) needs. For each label it builds the shell without that check, and sends it the shell's test requests that break the check. It names those that now get a reply. The rest are refused by a later check.
