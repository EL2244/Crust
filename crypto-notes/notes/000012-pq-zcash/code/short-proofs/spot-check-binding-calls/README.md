# Code for binding a long string by spot checks

These programs compute the tables of [How many hash calls must be checked to bind a long string](../../../notes/short-proofs/spot-check-binding-calls.md). Calls have 768-bit inputs and the attacker has $2^{128}$ queries, except in `growth.py` and the small tests. Moments and linear programs are computed in floating point.

Run a Python script from its own folder with `python3 NAME.py`; its output is stored in `NAME.out`. The scripts use NumPy, SciPy and mpmath. The environment variable `JOBS` sets the number of processes for `floors.py` and `window.py`. Each C or C++ file gives its compile command on its first line.

## Lower bounds

- `floors.py` evaluates Theorem 1 and solves the linear programs for Theorems 2 to 4. A line of output gives the bound's name, the level $\lambda'$, $\log_2 M$, the pair $(B',\kappa)$ for one attempt and for many, and then the lower bound on the checked calls. The names are `any` (Theorem 1), `one` (Theorem 2), `many` (Theorem 3), `both` (Theorems 2 and 3) and `saltN` (Theorem 4 with $p\le 2^N$). For `any`, the bound is followed by $m$ and $\log_2(1/\omega)$ at the largest count that is ruled out.
- `checks/margins.py` gives the margins of Theorem 1's entries in bits, computed at 30 digits.
- `checks/coupling.py` tests Lemma 2(a), 2(b) and the first term of 2(e) exhaustively on 24 tiny random schemes.
- `checks/many_coins.py` checks elementary steps of Lemma 3 and Theorems 3 and 4 numerically.

## The cascade

- `shapes.txt` lists the 13 shapes, last stratum first, each stratum as its number of calls `x` its digest bits.
- `window.py` checks the window condition on every shape and prints the longest string that it proves, as `Mmax`. It also prints the total calls, the digest bits, the batch challenge bits (`coin bits`) and $\log_2\sum n_s2^{\sigma_s}$, the sum in Proposition 1(c). Build `minplus.c` first.
- `checks/window_fine.cpp` checks the window condition again on a finer grid.
- `certificates.py` writes the Lean proofs of the window condition. `python3 certificates.py ../../../lean/short-proofs/spot-check-binding-calls/Shapes 34 37 39 42 43 45 47 49 50 52 58 65 73` regenerates all 13 files in under a minute, and prints the exponents that it chose (`certificates.out`).
- `search.cpp` finds shapes by local search, so their call counts are upper bounds on the best possible. It runs for a given time, and its results vary from run to run. The environment variable `SEED` may hold a starting shape.
- `examples.py` gives the worked window of Section D, the size of dense linear maps, the chain of single calls, the price of the calls outside the circuit, the bias of a batch challenge reduced modulo $\prod n_s$ and the price of grinding.
- `growth.py` checks the shape of Theorem 6 numerically at four sizes. A line of output begins with $q$, $\lambda'$ and $\log_2 M$.
