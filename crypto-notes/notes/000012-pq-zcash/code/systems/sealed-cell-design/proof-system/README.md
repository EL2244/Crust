# Tests of the proof system

These runs test the prover and verifier of [the cell prototype](../../../shared/cell-prototype) on the circuits of [the sealed-cell design](../../../../notes/systems/sealed-cell-design.md) and [the standard-parts design](../../../../notes/systems/standard-parts-design.md). `sh run.sh` rewrites the `.out` files, in about 15 minutes on 14 cores. It needs what the prover needs.

The yardstick is [a second verifier](../../../shared/sealed-cells/reference), written from Appendix G of the standard-parts design and, for wide shapes, from Section 2 of [the wide aggregation level](../../../../notes/short-proofs/wide-aggregation-level.md). It has its own field arithmetic, BLAKE3 and models of both blocks, sums every hint term by term, reads a region from the words that its digest covers, and runs on any processor. It takes each circuit's glue from the prover's set-up. With its own sum for the accumulator, it is a portable Check for registries whose accumulators have one value.

| Output | What it shows |
|-|-|
| `verifier.out` | The two verifiers agree on honest and junk proofs, and refuse a change to any word, also when the prover continues from the new challenges |
| `arithmetization.out` | The narrow block equals its model, in which the inputs fix every other bit. Proofs from tables that break a constraint are refused. A circuit that omits the test that a node's side is a bit accepts a false node |
| `hiding.out` | Masks can be solved for under another table, and cannot once a pad is withheld. The simulator that programs one call is accepted. Masks that are used again under other nonces give the table away |
| `startup.out` | The hash keys are distinct, the shapes meet hypotheses K3 and K6 of Appendix H, and the start-up tests find a missing check or an emptied table |
| `times.out` | Proving with and without the seeded pin, drawing masks from BLAKE2b, and checking, on one core of a Xeon Platinum 8375C |

The tests are in [`proof-tests`](../../../shared/sealed-cells/proof-tests). The *test circuit* there is a chain of hash calls with every kind of glue, which fills a shape and has many witnesses for one statement.

The cheating provers otherwise follow the honest strategy, so they test that constraints are enforced, and not the error bound. A changed bit that breaks no block, bit lane or glue may still be refused, because the prover keeps its old factors, or because the bit lies in the product lane. The tests of hiding sample the challenges, and leave out timing and the seeding of the masks.
