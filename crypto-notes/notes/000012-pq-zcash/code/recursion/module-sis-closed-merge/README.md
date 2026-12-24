# A lattice merge that verifies its own proofs: constants and sizes

These scripts compute the figures of [the page](../../../notes/recursion/module-sis-closed-merge.md). Run one as `python3 NAME.py`; its output is in `NAME.out`.

| Script | What it computes |
|-|-|
| `constants.py` | The constants of Sections A to D, the merges that wrap an unbounded count around $p$, and the bytes and permutations of Section F |
| `lattice_sizes.py` | The BKZ block sizes of Section F: our estimates, and the lower bounds that a lossy security reduction guarantees under the same formula |

[The prototype of the lattice-node design](../../systems/lattice-node-design/) runs a variant of this merge.
