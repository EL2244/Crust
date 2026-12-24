# Bits for the cell design

These programs go with [the cell design's transfer bounds](../../../notes/systems/cell-transfer-bounds.md). The scripts need only Python's standard library, and each prints the `.out` file of its name.

- `bits.py` evaluates Theorem E. It prints the figures of Section 4, and the cost of the five-way matches in Section 3. Each function names the lemma whose formula it evaluates.
- `readings.py` evaluates the same bounds under other readings: the classical allowance of each event, one-wayness granted at 128 bits, mining counted in $R$ or as honest work, and recording paid for with an associative memory.
- `work.py` counts the work of one extraction for each shape of [the prototype](../../shared/cell-prototype/README.md), in both hash modes, and the honest work per cell. `bits.py` allows more than these counts.
- `registry_sizes.out` lists the circuits of the prototype's tower in the standard mode with pruning on, with their shapes and the sizes of their matrices. It is the output of `cargo run --release --bin registry_sizes` in the prototype's folder, whose `counts.out` spells out the shapes by number.
