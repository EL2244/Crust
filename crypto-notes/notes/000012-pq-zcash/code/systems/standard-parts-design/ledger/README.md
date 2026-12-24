# The ledger of the standard-parts design

These runs exercise [the ledger crate](../../../shared/sealed-cells/ledger/) on the rules of [the page](../../../../notes/systems/standard-parts-design.md), in forms 0, 1 and T. `sh run.sh` rewrites the outputs, and `sh run.sh bench` the times. The files are those of [the base design's folder](../../sealed-cell-design/ledger/).

`flows.out` also has a chain that moves from form T to form 1, and the hash-based variant of Appendix K at 4, 8 and 16 checks. In form 1, `forced.out` has a miner seal each forged transaction. `second.out` also compares ML-DSA-87 keys and signatures with a library's.
