# Proof shapes of the hash-node design

A *shape* is a parameter set of [the prover](../../../shared/cell-prototype), and `shapes.txt` lists those of [the hash-node design](../../../../notes/systems/hash-node-design.md).

- `model.py` computes a shape's conditions, length, verifier calls and round errors, by Theorem I of [the standard-parts design](../../../../notes/systems/standard-parts-design.md) and Theorem A of [the pinned last level](../../../../notes/recursion/pinned-folding-level.md).
- `rounds.py` prints these for each listed shape, with the calls of the aggregation steps.
- `search.py` finds shapes for a given room. With no arguments, it prints the best shapes near those in use, and shapes without the pin and for the design's Section E.2.

`sh run.sh` rewrites the `.out` files, checks the model against the prover's own counts in `prover.out`, and checks that the prototype uses these shapes. It needs Python and what the prover needs.
