# Code for lattice signatures with rerandomizable keys

A reference signer and verifier for [the scheme](../../../notes/keys/rerandomisable-lattice-signatures.md), and the scripts behind its parameters. They need gcc, and Python with numpy, scipy, sympy, mpmath and python-flint. `sh build.sh` makes the tables and outputs, and `sh build.sh runs` also makes `runs.out`, in about two hours on one core.

There are two parameter sets. `full` is the scheme's, with $(k,\ell)=(6,10)$. `small` has $(k,\ell)=(1,2)$, and serves to test the sampler on many trials.

| File | What it does | Output |
|-|-|-|
| `tables.py` | Builds a set's integer tables. Bounds $V$, $\varepsilon$, $\eta_K$, $\nu_0$, $p_0$ and the mass outside the masks' support, in interval arithmetic. | `table_*.h`, `tables_*.out` |
| `key_law.py` | Bounds $\Psi$, the terms of $\mathcal{X}$, $`p_{ok}`$, $e_U$ and $\chi_0$, in interval arithmetic. | `key_law.out` |
| `sizes.py` | Computes the norms of the Module-SIS instances, core-SVP block sizes, the tails of $`t_{lo}`$ and of the link's cap, and the constants of Appendix A, in floating point. Searches a grid for the shortest sets at the SIS block sizes of ML-DSA-65 and ML-DSA-87. | `sizes.out` |
| `alternatives.py` | Estimates the sizes with the usual rejection step, for uniform and Gaussian masks, and with Gärtner's step. Takes about seven minutes. | `alternatives.out` |
| `bounds.py` | Computes what the theorems give at the full set, from the outputs above: a matrix or a shift drawn from a 32-byte seed, the forgery bounds under a model of the solvers, and the width of a bimodal mask. | `bounds.out` |
| `signer.c` | Signs and verifies. Also checks the cells of the mask tables, measures the errors of the exponential and of the step weights, prints the step tables on four lines, and tries signatures that fail one test of the verifier. | `checks.out` |
| `runs.py` | Pools long runs of the signer, one of them with $s=0$. | `runs.out` |

The grid search estimates bytes by entropy. Its proportions and its 18 bytes of coding slack are fitted to the full set, so it returns that set's 7,992 bytes by construction.

In `runs.out`, `rate` is the fraction of trials that pass the exact test, to be compared with $p_0$. The small set and the long runs of the full set stop at that test, so they show `ok 0`. Three controls break the sampler on purpose, to show what the statistics can see. In the first a step never fails, in the second there is no exact test, and in the third the steps are also uncentered.

The signer is written to study the sampler, and does not run in constant time. It seeds its randomness from counters, omits the test on the norm of the mask, and has no serializer. [The firmware](device/) runs in fixed time on an emulated Cortex-M4, and writes whole signatures.
