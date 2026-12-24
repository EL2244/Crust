# Form T of the standard-parts design

`sh run.sh` runs the crate [`tower`](../../../shared/sealed-cells/tower) on the value proof and the ML-DSA-87 authority proof of [the standard-parts design](../../../../notes/systems/standard-parts-design.md) (F.7 and F.8), and rewrites the outputs below. It needs AVX-512 with GFNI and about 8 GB of memory. The circuits, the planner and the benchmark are those of [the sealed-cell tower](../../sealed-cell-design/tower), and the shapes are the constants `UNPINNED` and `PINNED_T` in `src/lib.rs`.

| Output | What it holds |
|-|-|
| `counts.out` | Hash calls, capacity, object size and round error of each circuit, the counts of hypothesis K6 in H.1, and the test that keys are distinct |
| `plans.out` | Dry runs of the planner, with the rank at which each reaches shape D |
| `tests.out` | The tallies of `tests/form_t.rs`, and the experiment on Bind |
| `bench.out` | Single-core medians on distinct payments with real wallet proofs |

The tests seal one list from five histories, alter bytes, force the prover to run on bad wallet proofs, and plant faults for set-up and start-up to find. One test moves a false claim into the accumulator's second value and proves it up to the seal, whose proof verifies. The claim is rejected only when that value is evaluated. The experiment on Bind tries to cancel a false claim of a value proof with each element of the authority proof's claims, the region's included.
