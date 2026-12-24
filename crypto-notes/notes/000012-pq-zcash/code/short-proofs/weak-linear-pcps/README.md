# Arguments from weak linear PCPs

This folder holds the code for [the page on weak linear PCPs](../../../notes/short-proofs/weak-linear-pcps.md).

| File | What it does |
|-|-|
| `constants.py` | Evaluates the constants of Lemma A and Theorems 2 and 3 |
| `params.py` | Holds the parameters of the LWE instance. Computes their block sizes with [`lattice_size.py`](../../shared/lattice_size.py), the noise bound $\beta$, the losses and statistical term of Theorem 2, the bounds of Theorems 3 and 4 at these sizes, the smoothing error after Theorem 6, and the sizes. With `--header` it prints `params.h` |
| `pcp.h` | The instance of Section 4: square program, three levels of keys, prover, packer and check |
| `prims.h` | SHAKE256, AES-256 in counter mode, the fields, the samplers and bit packing |
| `pcp.cpp` | One period, in the five steps of "Opening a proof in public", and the tests |

Both scripts use nothing beyond Python's standard library. What they print is saved in `constants.out` and `params.out`.

`bash run.sh` compiles the program, runs the tests, then runs one period for each of the full parameter sets. It depends on GCC with libquadmath and on a processor with AVX-512 and VAES. The whole run lasts around three minutes on one core. `run.out` holds its output. The timings it sends to standard error are collected in `times.out`: three runs of each set, on one core of a Xeon Platinum 8375C, with GCC 13.3.

The circuit chains gates $(v_{i+1}+2v_i+i+1)^2=v_{i+2}$, and the statement is the value at the end of the chain. It sets the sizes and is not hard to invert. A value that is not a square serves as a false statement. The tests run at toy dimensions but compute $\beta$ from the same formula. They confirm that honest proofs are accepted, that false statements and altered messages are rejected, and that a prover given a malformed key does not open its answer. Two tests mount attacks that the step order rules out: forgery by a prover who sees the challenge early, and recovery of $t$ from a key released at two challenges.

The Gaussian sampler uses a table of 63 probabilities held to 112 bits, and this shifts one sample by a statistical distance of at most $2^{-104}$.

All randomness, the verifiers' seeds and the provers' keys included, comes from fixed test seeds, so repeated runs print the same output. One process plays every party, and the code is not constant-time.
