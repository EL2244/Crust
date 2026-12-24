# The tower of the sealed-cell design

`sh run.sh` runs the programs of the crate [`tower`](../../../shared/sealed-cells/tower) for [the sealed-cell design](../../../../notes/systems/sealed-cell-design.md) (A.3, G.1, G.5 and G.8), and rewrites the outputs below. It needs AVX-512 with GFNI and about 6 GB of memory, and takes about half an hour on eight cores.

| Output | What it holds |
|-|-|
| `counts.out` | Hash calls, capacity, object size and round error of the 17 circuits, and the test that keys are distinct |
| `plans.out` | Dry runs of the planner, which plan the merges without proving them, and the rank at which each reaches shape D. The times there add up rough prices of the steps |
| `tests.out` | The tallies of the tests, and the experiment on Bind |
| `bench.out` | Single-core medians on distinct payments with real wallet proofs, and the same for the joined and single-proof variants |

The tests in `tests/tower.rs` check the relations directly. They seal random lists from random histories of arrivals, releases and cuts, and run an attack on each named check of the applications, the slots and the receipt of objects. Each attack must fail, and must win once its check is deleted. The tests in `tests/real.rs` use real proofs: histories that reach all twelve steps, altered bytes, provers forced to run on false witnesses, and the tests of start-up, with an altered matrix in each circuit. The test in `tests/wires.rs` counts the words that the glue leaves free in each circuit of this tower and of form T.

The experiment on Bind takes the elements that define an authority proof's claims as free words, and solves for one of them to cancel a false claim of a value proof. It then runs the fold outside the circuit, after testing that it gives the accumulator of a real step, and decides the accumulator. Elements that weigh empty matrices have no effect on the claim.

The planner takes the least rank for each of its three dry runs, and proves the cheapest of them. The joined variant's first level has no Bind, since it folds no value proof.
