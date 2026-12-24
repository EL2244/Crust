# Code for list rejection

These scripts compute the bounds and run the simulations of [List rejection and a 2.9 kB rerandomizable signature](../../../notes/keys/list-rejection-signature.md). The signer, its verifier and the device code are in [`signer/`](signer/). The scripts need Python with numpy, scipy and mpmath. Each `.out` file is the output of the script of the same name, run with `python3`.

| Script | What it does |
| --- | --- |
| `sets.py` | Defines the six parameter sets, key sampling and the integer key filter. The filter's constants are in `filters.txt`, one set to a line: set, p_hi, p_lo, x, Y. |
| `filters.py` | Measures the key filter's pass rate. `filters.py make` derives filter constants as quantiles of sampled keys. |
| `overflow.py` | Bounds the overflow term (Lemma 12), searching in double precision and evaluating in interval arithmetic. It also gives the first term of Lemma 11 for exact tables. |
| `overflow_sample.py` | Compares Lemma 12 with a Monte Carlo estimate in set 3, at values of M small enough for overflow to be seen. |
| `side_conditions.py` | Evaluates the numerical inequalities of sections E and G. |
| `bytes.py` | Adds up the bytes of an action, counts the bits of a challenge, and estimates the size of the relation in a circuit. |
| `rows.py` | Computes the masking exponents, the linking bounds, the losses in Theorems 2 and 4, the terms of Lemma 19 and Proposition 20, and the estimate of trials with one challenge. It reads `overflow.out`, `filters.out`, and the signer's `tables.out` and `rates.out`. |
| `reach.py` | Finds the numbers of queries at which the bounds of Theorems 2 and 4 and Proposition 15 become void, evaluates Theorem 4 at the list queries of a year's spends, and counts the circuit's hashing with SHAKE256. It reads `rows.out`, `sizes.out` and the signer's `rates.out`. |
| `sizes.py` | Prints core-SVP block sizes, using [`lattice_size.py`](../../shared/lattice_size.py). |
| `one_challenge.py` | Models the size of an action, and minimizes it with the list of set 3 and with a single challenge. It runs for several minutes. |
| `pick_tests.py` | Simulates, in set 3, the bias from skipping challenges, the pick's hit rate for each key, and what our signer gives away if the element g of its pick leaks. |

The filter of set 3 is a parameter choice, and `filters.py make` gives the other five, at quantile levels fitted to it. The choice of filter affects only the pass rate and the overflow bound, and both are computed from `filters.txt`.

The simulations use ideal Gaussian nonces and double precision.
