# Figures for the ledger rules

`figures.py` evaluates the race bounds and byte counts of [Ledger rules for a block proof without recursion](../../../notes/systems/seal-ledger-rules.md). Its inputs are the proof and body sizes of the sealed-cell design and of the flat authority proof. It evaluates formulas and does not simulate a ledger.

`archive.py` estimates what an archive saves by making covers, from [the benchmark of the one-layer seal](../standard-parts-design/one-layer-seal/bench.out), counts the seals in a busy block, and evaluates Proposition K at two seals, with the time per payment of [a seal of P and Au](../../signing/flat-authority-proof/prototype/seal.out).

`retarget.py` simulates block times under a short-window rule for targets, to find the growth that clause G1 needs.

Each runs under `python3` with no arguments, and its output is in the `.out` file of the same name.
