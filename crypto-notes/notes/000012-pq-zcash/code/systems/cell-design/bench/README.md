# The cell design in both hash modes

These scripts run [the cell prototype](../../../shared/cell-prototype) in the standard mode and in the keyed-data mode, for Appendix E of [the cell design](../../../../notes/systems/cell-design.md) and Section 7 of [the page on the standard mode](../../../../notes/systems/cell-standard-blake3-mode.md).

- `sh run.sh` times each program on one core, taking the two modes in turn, and writes `standard/NAME.out` and `keyed/NAME.out`. The first line of each file names the processor. `bench_cell` and `bench_line` prove one cell at both depths of the note tree and then a block of 512, with the preimage-proof and the line signature. `bench_nodes` and `bench_proofs` add absence checks and trie updates, `bench_stamp` runs the narrow merges, `bench_native` the tries outside the circuit and `kem` the trials of a scan.
- `sh tests.sh` runs the tests in the keyed-data mode and prints `keyed/tests.out`. They include the attacks on the cell with real proofs, a block proof over cells with different anchors, and the check for unconstrained words in the merge circuits.
- `python3 table.py` collects the figures of those pages from the files, as medians with their ranges, and prints `table.out`.

Sizes and call counts are in `counts.out` and `counts-keyed.out` of the prototype. Proofs with ternary trees vary in length by about 1%, since a path sends three or four siblings for each three bits of its index.
