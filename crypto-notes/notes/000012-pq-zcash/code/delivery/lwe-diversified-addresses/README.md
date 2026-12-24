# The diversified KEM with shorter ciphertexts, or on eight samples

These programs compute the bounds and estimates of [the diversified KEM with shorter ciphertexts](../../../notes/delivery/lwe-diversified-addresses.md), and implement its eight-sample set D87 and its check field. They need gcc with OpenMP on x86, and Python 3 with numpy, mpmath and pycryptodome. `time.sh` also needs Rust.

## Bounds and estimates

| Command | What it gives | Stored output |
|-|-|-|
| `sh run.sh gaussian` | The failure bound of the Gaussian sets (Lemma 9) | `failure_gaussian.out` |
| `sh run.sh plain` | A simpler and weaker bound for L34 and L35, without that lemma's tilting step | `failure_plain.out` |
| `sh run.sh eight` | The failure bound of D87 and its rounding variants (Lemma 15) | `failure_eight_sample.out` |
| `sh run.sh sampler` | The sampler's table sizes and error terms (Lemma 4), one line each for L34, L35, L24 and D87, from the cell prototype's [`table.py`](../../shared/cell-prototype/delivery/c/table.py) | `sampler.out` |
| `sh run.sh search` | A search for Gaussian sets with shorter ciphertexts, and the bit widths next to those of Appendix J (`search.py`) | `search.out` |
| `python3 kernel.py` | The constants of the signed kernel (Lemma 16), and how close a sum of two narrow Gaussians is to a wide one (Lemma 12) | `kernel.out` |
| `python3 bounds.py` | The other constants in the proofs, the evaluated bounds, the Module-LWE terms under the core-SVP cost, the counts of Lemma 18, the bytes scanned and the estimates of Appendices J, K and M. It reads [`lattice_prices.out`](../../shared/lattice_prices.out) | `bounds.out` |
| `python3 sizes.py` | BKZ block sizes by the core-SVP estimate | `sizes.out` |
| `python3 many_samples.py` | The costs of coded-BKW and [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) with unlimited samples, also for the sets of five other pages | `many_samples.out` |

Each failure bound is a union bound over every choice of four coefficients and their signs. It is evaluated in floating point, with the Chernoff parameter chosen from a grid. It takes the Gaussians to be exact, so the sampler's error comes on top. In `failure_gaussian.out`, the deviation `sd/q` leaves out $e_2$ and the rounding of $v$, though the bound includes them.

## Implementations

`d87.txt` defines D87 byte by byte, and the set's id hashes it. `d87.h` implements it in C, on the cSHAKE256 of `cshake.h`, and `d87.c` holds the tests and timings. `d87.py` is a second implementation, with plain integers, which recomputes the sampler's tables and every line of `d87_vectors.txt`.

`check_field.c` adds the check field of Appendix K to the cell prototype's C code for L34, and implements the two-stage trial over a list of keys.

| Command | What it does | Stored output |
|-|-|-|
| `sh d87.sh test` | Round trips, noise, seven classes of forged ciphertexts and the vectors on four targets | `d87.out` |
| `sh d87.sh vectors` | Writes the test vectors | `d87_vectors.txt` |
| `sh check_field.sh test` | Reproduces L34's vectors, and compares the two-stage trial with whole trials on eight kinds of ciphertext | `check_field.out` |
| `sh time.sh build`, then `sh time.sh run` | Times all the sets on one core | `time.out` |

The tests draw keys and seeds from a fixed stream. [The leak tests](../../../bench/ct/README.md) cover `d87.h` and the two-stage trial.

The Gaussian sets are implemented in [the cell prototype](../../shared/cell-prototype/delivery), which has a Rust crate and byte-level definitions for L34 and L35, a C prototype that also covers L24, a Python implementation and test vectors.
