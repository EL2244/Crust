# The one-layer seal

The sealer and the checker of Appendix F of [the standard-parts design](../../../../notes/systems/standard-parts-design.md) are the crate `seal` of [`shared/sealed-cells`](../../../shared/sealed-cells/), and the second interpreter of F.6 is the crate `program-test`. The sealer's layers and commitment are the kernels of [`shared/proof-node`](../../../shared/proof-node/), under SHA-256. The checker is written separately, in Rust, and calls none of them. The code needs gcc with OpenMP, and AVX-512 with GFNI, VPCLMULQDQ and the SHA instructions.

`sh run.sh` rewrites all outputs but `bench.out` and `tables.out`, in about an hour on twelve cores. `sh run.sh bench` rewrites those two: it runs the lines of `runs.txt` on one core, and needs 36 GB. Set `PROOFS` to a directory to keep the wallet proofs between runs.

| Output | What it shows |
|-|-|
| `formats.out` | The two programs, and the listed formats with the parameters of each level. `seal_shapes` finds a shape by weighing bytes against a rough model of the time |
| `levels.out` | From `levels.py`: the errors of Lemma B3 of [the lemmas on folding](../../../../notes/recursion/sampling-folding-encoding-lemmas.md) for those levels, in exact arithmetic |
| `tests.out` | An attack on each check of the checker, which must fail, and must succeed once the check is left out. Also seals with a flipped bit, three faulty programs under which a forged proof is sealed, and a proof that the layers' constraints fix every committed bit of a call |
| `program_test.out` | The table of F.6 |
| `bench.out` | Sizes, times and memory for F.4 |
| `tables.out` | From `tables.py`: the medians of `bench.out`, and the errors of the runs at unique decoding |

A program is recorded from the tower's in-circuit verifier. Its words are those of the calls, the auxiliary words, the statement and `reg`. `Rules::start` runs the program test on forty junk proofs in each lane. The test covers shapes without the seeded pin, so programs for pinned proofs, which the runs of [the flat proof](../../../signing/flat-authority-proof/prototype/) and of [the three-hash ladder](../../../quantum-proofs/three-hash-ladder/) use, are untested.

The test that no fact is `Z` has no attack, since no proof with that root can be made. The kernels keep global state, so a process holds one sealer at a time. Nothing here is constant-time.
