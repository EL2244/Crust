# leak-demo

The crate pairs a FROST-like threshold signer for ML-DSA-65, one that never rejects, with the averaging attack that recovers its key. The signer is insecure on purpose. Its key follows FIPS 204 to the letter and is split into Shamir shares modulo $`q`$. Each party makes its Gaussian nonce piece locally, the commitment is left open, and there is no rejection test. In the absence of that test, averaging the observed responses recovers the key. [Leaks and counts](../../../ideas/walls/leaks-and-counts.md) is the companion page, and the theorem is written up in the [proof file](../../../proofs/lower-bounds/leak.md).

## Running

From code/, run:

    cargo run --release -p leak-demo --example demo                   # 67 of 100, fresh key, two minutes on 10 cores
    cargo run --release -p leak-demo --example demo -- 17 25 no 1     # T, N, no or reject, seed
    cargo test -p leak-demo

The seed decides a run's output, and the number of threads has no influence on it. Counts may differ between platforms, depending on their floating-point library. The runs below left their output in results/.

## Results

| T of N | Rejection | Seed | Responses seen at the end (log2) | Key found, forgery verifies | Proved count (log2) | Valid signatures |
|-|-|-|-|-|-|-|
| 3 of 5 | none | 1 | 24.75 | yes | 25.66 | 89.2% |
| 7 of 10 | none | 1 | 23.50 | yes | 24.45 | 89.2% |
| 17 of 25 | Gaussian | 1 | 23.19 | no | 23.19 | 89.2% |
| 17 of 25 | none | 1 | 22.50 | yes | 23.19 | 89.1% |
| 17 of 25 | none | 2 | 22.75 | yes | 23.19 | 90.2% |
| 17 of 25 | none | 3 | 22.37 | yes | 23.19 | 89.2% |
| 67 of 100 | none | 1 | 20.12 | yes | 21.25 | 89.1% |
| 67 of 100 | none | 2 | 20.37 | yes | 21.25 | 90.0% |
| 67 of 100 | none | 3 | 20.37 | yes | 21.25 | 89.1% |

The proved count is the number of responses at which [Corollary 2](../../../proofs/lower-bounds/leak.md#the-rounded-mean) puts the success probability for all of $`\mathbf{s}_2`$ at 1/2. It is enough for five of the six polynomials in $`\mathbf{s}_2`$ to be correct, since solve leaves out one row of $`\mathbf{A}`$. The estimate is evaluated in eighth-of-a-bit steps, and the output shows every fourth evaluation. All runs without rejection recover the key before reaching the proved count. The control, which has a Gaussian rejection test, does not.

## Setting

Signing is done by T of N parties, always the same T. One of them is honest. The other T − 1 stick to the protocol, pool everything they see, and draw the sum of their nonce pieces as a single sample. If T = 1, a curious coordinator plays the attacker. The standard deviations of the full nonce are 124,000 and 10,500. The attack's inputs are the honest party's two messages, the corrupt parties' shares and $`\mathbf{t}`$, which in this setting is public down to its low bits. From these inputs it averages the responses, rounds the resulting estimate of $`\mathbf{s}_2`$, solves for $`\mathbf{s}_1`$, and signs with the FIPS 204 signer.

The control adds a Gaussian rejection test, computed with the key, that withholds responses. That test is exact while its statistic stays within 4.4 standard deviations. The demo reports how many attempts go beyond that: 117 of 33.6 million.

## Code layout

In src/signer.rs, commit, derive, respond and assemble make up the two signing rounds. The attack lives in src/attack.rs as unmask, Sums, solve and forge.

## Verification

The attack's estimator is the subject of the theorem [LowerBounds.Leak.Main.insiders](../../../lean/LowerBounds/Leak/Main.lean#L12 "LowerBounds.Leak.Main.insiders"). The last column of the [table of crates](../../README.md) notes whether the code is tied to Lean.

## Limitations

No part of the code runs in constant time. The sampler works in floating point, draws each pair's radius and angle from no fewer than 52 bits, and truncates the radius at 6.8 standard deviations. Floating point is not limited to the sampler: the control's rejection test and the measurement of the error bring the key into floating point.

On the control we try two statistics, the mean and the offset from 4,096 rays. The mean turns up nothing. If the sampler is swapped for a variant that reads its angles from a table, the offset uncovers the key after 4 to 6 accepted responses at 17 of 25 and 256 to 1,024 at 67 of 100 ([test](../attacks-general/tests/rays.rs), [variant](../attacks-general/variants/rays.toml), [output](../attacks-general/variants/rays.out)). Since the test's bound varies with the length of the key, the fraction of accepted attempts betrays that length. Key, dealing and nonces follow the seed and not T, so runs on one seed at two thresholds must not be read together: one shared attempt gives the key.
