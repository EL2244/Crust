# The prototype's runs

The circuit of [the flat authority proof](../../../../notes/signing/flat-authority-proof.md), whose names this page uses, is the crate `flat` of [`shared/sealed-cells`](../../../shared/sealed-cells/), on the cell prototype's proof system. `sh run.sh` rewrites the outputs. It needs AVX-512 with VPCLMULQDQ and GFNI.

| Output | What it shows |
|-|-|
| `../shapes.txt` | From `shapes.py`: the shortest two-level shapes with a round error of $2^{-132}$, for 3, 4, 8 and 16 checks. The sets f, m and s double the size of the first code's strata in turn. S and F name the shapes for ML-DSA-87 with a shared matrix and with standard keys |
| `keys.out` | Lemma K′ on the matrices of P and A: the key under which each hash call starts, the counters that are not constants (34 nonces in each signature check), and the 4,096 keys of $K_0$ against all others |
| `tests.out` | Honest proofs, and an attack on each named check of the relation. An attack must fail, and must succeed once its check is deleted, both on the relation and through a prover that is forced to prove it. The test that $\mathrm{nm}$ is a bit has no attack, since the other checks then force an empty mask. Then P under $a=2$, the prover's list, shares and the assembler, and a search of the matrices for words that no constraint fixes |
| `bench.out` | Sizes and times beside Au, with the seeded pin and without it, and the variant in Appendix K of [the standard-parts design](../../../../notes/systems/standard-parts-design.md). Proving includes the host's check of the signatures and of the finished proof. The last lines split the prover's time on A16f by phase |
| `mldsa.out` | The same relation on 4 and 16 checks of ML-DSA-87 |
| `tower.out` | The variant's payments merged by the tower of the standard-parts design, in a block of 512. This run takes about ten minutes on one core and 4.5 GB |
| `seal.out` | From `seal.sh`: [the one-layer seal](../../../systems/standard-parts-design/one-layer-seal/) over 512 proofs of one kind, and over 512 of P with 512 of A16f or Au. The lines of `seal-runs.txt` take a faster shape first and then a shorter one. For Au the program also computes the statement from the accumulator, and accumulation decides it as a third hint |

The saved times are medians on one core of a Xeon Platinum 8375C. The verifier's calls include those for the statement.
