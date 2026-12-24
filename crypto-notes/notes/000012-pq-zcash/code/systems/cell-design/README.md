# Code for the cell design

These programs go with [the cell design](../../../notes/systems/cell-design.md). Each one's output is stored beside it as `NAME.out`. The design's Rust prototype is in [`../../shared/cell-prototype`](../../shared/cell-prototype/README.md), whose README says what it needs.

## The price rule

The fee follows a public price that rises when blocks are more than half full and falls when they are less (A.9). The programs in `price-rule` test that rule.

| Command | What it does |
|-|-|
| `python3 bounds.py` | Tests the bounds of A.9 on how fast the price moves, in exact integers, over 1.7 million states and 300,000 changes of branch, and finds no violation. It also counts counterexamples to four tighter bounds that A.9 does not claim, and computes what it costs to drive the price up by filling every block |
| `node load.js` | Simulates the price under steady demand, sudden demand, floods and miners who empty or stuff their blocks. It includes an example payment for trie updates, which is not part of the rules |
| `node races.js` | Asks whether fees tempt a miner to fork: it computes the least share of hash power at which mining a full block again, to take its fees, pays better than extending it |

The simulation treats demand as a fluid with constant elasticity, and its constants are examples.

## Costs and tests

| Command | What it does |
|-|-|
| `sh scan.sh` | Times the KEMs and the trials of a cell, with AVX2 and with SSE2, and counts the operations of the device's checks (B.4, B.8). The column `blake` includes the expander's calls of SHAKE256, one permutation each: 5 for an input, 2 for an own output, and 1 for a payment or an address |
| `sh slot.sh` | Counts the cell's hash calls under each signature, and measures the prover's memory (Appendix E) |
| `sh pruning.sh` | Times the proofs of absence and insertion, and the validator's handling of nullifiers (Appendix E) |
| `python3 traffic.py` | Computes bytes, downloads, storage and cores under load from the lengths of A.6 and the saved times, with the estimates of device cycles and the comparison with Tachyon |
| `python3 side_figures.py` | Adds up the client's time beside a detection server (B.8), estimates the cycles of the KEM's self-test on the device (B.10), and evaluates what Lemma D, Theorem D and the failure terms ask at the design's counts (C.5, C.10) |
| `python3 certificates.py` | Evaluates Theorem I of [the standard-parts design](../../../notes/systems/standard-parts-design.md) on the prototype's shapes in both hash modes, in exact arithmetic, tests the conditions of G.1 there, and finds a proximity certificate for each unpinned level (A.8) |
| `python3 losses.py` | Computes a payment's share of the block proof, the loss of the KEM's reduction for senders, the quantum bound without the theorems on the pin (A.8), the quantum cost of deepening the tries (A.11) and the term for a repeated diversifier (B.5). It also tests the bound of A.9 on a rise of the price at a new branch |
| `python3 retries/runs.py` | Runs a small model of the retry rules, tests the clauses of Lemma Y against every fork of the chains made so far, and names the cause of each double payment (B.13). It then deletes one rule at a time. Each deletion breaks a clause, except that of the step on heirs, which only moves an entry from part (a) to part (b) |
| `sh tests.sh` | Runs the prototype's tests of the ledger and the tries, and keeps the counts that Appendix G quotes |

[The folder `bench`](bench/README.md) times and tests the prototype in both hash modes. [The folder `circuit-checks`](circuit-checks/README.md) runs [the Lean checkers](../../../lean/systems/cell-design/README.md) on the prototype's circuits and on honest assignments (C.12).
