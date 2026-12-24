# One lattice answer for both spend authority and balance

A prototype of [the scheme](../../../notes/signing/authority-balance-answer.md), from key generation to the verifier, and the calculations that size it. `sh run.sh` compiles `fixed_point_kernel.c`, with the integer routines that it shares with [the balance argument](../../commitments/field-challenge-stateless-balance), and writes the `.out` files. It needs gcc, NumPy, SciPy and mpmath.

- `sets.py` lists the six parameter sets of Section F, and the two sets of the separate *baseline signature* that they are compared with. G means Gaussian secrets and T ternary.
- `fixed_point_kernel.c` has the Gram–Schmidt step and the table kernel of the prover.
- `proof.py` has the rows, the prover, the verifier and the encoding of proofs.
- `scheme.py` has the scheme of Section B, with a switch that turns off each tested rule, and the baseline signature.
- `runs.py honest` verifies honest and altered transactions, counts their bytes, and sends the device requests with short lists. `runs.py rules` plays each attack on the scheme with its rule off and then on. `runs.py time` prints times and counts of ring products; `time.out` is from one core of a Xeon Platinum 8375C.
- `constants.py` evaluates the error terms of the lemmas and theorems for the six sets, in floating point, and checks the conditions on their parameters. It also prints what the honest parties' own queries add to the bounds.
- `baseline_size.py` computes rejection constants and core-SVP block sizes, and searches a grid for the smallest baseline signature. It gives the baseline the same slack in its norm bounds as the six sets have.
- `costs.py` estimates the early proof in hash calls, and computes the export, the matrix, the adverts and the sums with a separate signature. It reads `honest.out` and [the balance argument's sizes](../../commitments/field-challenge-stateless-balance/closes.out).

The prototype exercises the lattice part of the scheme. The KEM and the early proof are ideal tables, notes are placeholders without ciphertexts or paths, and SHAKE256 with ChaCha20 serves as every hash, PRF and generator. The verifier takes parsed arrays. The test that picks the counter and the tables that encode proofs use floating point, the error of the sampler's tables is not certified, and the code is not constant-time.
