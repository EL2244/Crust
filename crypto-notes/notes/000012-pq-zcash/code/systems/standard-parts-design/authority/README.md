# The authority proof A

These are the runs behind Appendix E and part of G.9 of [the standard-parts design](../../../../notes/systems/standard-parts-design.md). The code is in [`shared/sealed-cells`](../../../shared/sealed-cells/): the crate `flat` has the relation of E.3, `rows` builds the constraints of [`signature-rows`](../../../shared/signature-rows/) for the cell prototype's proof system, and `mldsa` joins them. The region's rounds are in that proof system's `prove.rs` and `verify.rs`, the table $M_2$ is in `second.rs`, and the fold with two values is in the crate `step`.

`sh run.sh` rewrites the outputs in about a quarter of an hour. It needs AVX-512, and Python 3 with the package `blake3`.

| Output | What it shows |
|-|-|
| `bench.out` | Sizes, counts, times and memory of A for $r=1$ to 4, without the seeded pin and with it, of A on the adder ring and on a shared matrix, and of P (E.8 to E.10). Proving includes verifying $r$ signatures, building the witness and checking the result |
| `bench_plain.out` | A for $r=1$ to 3 without the seeded pin, on a build without GFNI and wide carry-less multiplication |
| `key_digest.out` | The key digests of two test keys, recomputed by `key_digest.py` from E.1 |
| `edges.out` | The check against the crates `fips204` and `ml-dsa`, on honest, altered and boundary signatures |
| `parts.out` | The range and hint constraints on all values, the weight, the sampler, the bounds on the product lane's sums, and the adder ring against both crates |
| `flips.out` | One bit flipped in each word of a check |
| `attacks.out` | An attack on each named constraint. It must fail, and must succeed once the constraint is deleted |
| `forced.out` | False witnesses forced through the prover |
| `evaluators.out` | The evaluator test, three planted faults, and a forgery against tables with eight constraints blanked (E.6) |
| `keys.out` | The key of every hash call in A (E.6) |
| `lane.out` | Two provers whose witness fails only the product lane, against the verifier and against a verifier with one term deleted (G.9) |

The script first runs the crate's tests: the bit constraints of the checks are shifted copies, and the named checks of the step Ml each stop an attack. It also writes `mldsa-option.out` in [the sealed-cell design's folder](../../sealed-cell-design/), for the option of A.3 and G.4 there. The saved times are from one core of a Xeon Platinum 8375C.
