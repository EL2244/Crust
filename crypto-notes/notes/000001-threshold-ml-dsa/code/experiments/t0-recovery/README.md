# t0-recovery

Given the public key and signatures from an unmodified FIPS 204 signer, this crate recovers $`\mathbf{t}_0`$, the low part of an ML-DSA-65 public vector. It then proves with integer arithmetic that no other value is consistent with those signatures. The lemma checked here is stated in [The low bits of the key can be given away](../../../proofs/low-bits.md), along with a report of the runs, and [The ladder, design by design](../../../security/ladder.md) shows where it is used.

## Background

FIPS 204 already notes that $`\mathbf{t}_0`$ need not be kept secret. [Azevedo Oliveira, Calle Viera, Cogliati and Goubin, 2025](https://eprint.iacr.org/2024/1373) recovered it with linear programming, using between 200,000 and 500,000 signatures. For ML-DSA-65, the crate does the recovery with a heuristic search and certifies the result in integers. A second solver performs a single projection per signature.

## Assumptions

It is assumed that an honest, unmodified FIPS 204 signer produced the signatures, on messages with an empty context. Nothing but public data is read by the crate, which computes neither $`\mathbf{s}_1`$ nor $`\mathbf{s}_2`$. The examples and the benchmark do take $`\mathbf{t}_0`$ from the secret key. They use it solely for comparison with the result and for counting.

## Running

    cargo run --release -p t0-recovery --example demo
    cargo test -p t0-recovery
    cargo bench -p t0-recovery --bench rows
    cargo run --release -p t0-recovery --example measure aws 1 655360 2621440 rows.bin

The demo signs roughly 600,000 messages, which needs between three and five minutes of processor time. If it has no result after $`2^{20}`$ signatures, it stops. Because the benchmark signs with fips204 from fixed seeds, its counts do not vary from run to run. However, the search calls the system's `exp` and `ln`, and their last bits can differ between machines and could change the count. The script [runs/run.sh](runs/run.sh) applies `measure` to 18 keys, solves linear programs on two of them with runs/cube.py (it needs numpy and highspy 1.16.0) and condenses the logs with runs/condense.py. The results are combined by [ladder-t0-run.py](../../calc/security/ladder-t0-run.py).

## Method

Every signature supplies the identity shown in the table's first line. The solvers operate on constraints of the form given in the second line, referred to here as rows. For each step of the recovery, the table gives the code that implements it.

| Step | Item |
|-|-|
| $`\mathbf{u} = \mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d - 2\gamma_2\mathbf{w}_1 = \mathbf{r}_0 + c\mathbf{t}_0`$ | `open` |
| one constraint $`\lvert u - \langle a, x \rangle \rvert \le B`$ | `Row` |
| a candidate, by rounding a centre of the polytope | `Search::add`, `Search::refine` |
| the tight rows, each turned toward the feasible side | `Search::tight` |
| the proof that the tight rows leave exactly one point | `Certificate::find`, `Certificate::check` |
| the fewest rows for which such a proof exists | `Certificate::least` |
| projection onto the most violated row | `Projection::add` |

## Trust and limits

Nothing in this crate is covered by a refinement proof to Lean. The `Pinned` verdict depends on `open`, `Row`, `Search::tight` and `Certificate::check`, which all compute in integers. The search, a floating-point heuristic, can fail to find $`\mathbf{t}_0`$, but a wrong candidate has no certificate and never gets the verdict `Pinned`. The projection solver does not produce a certificate.

## Measurements

See [Measured rows](../../../benchmarks/designs/t0-recovery.md).
