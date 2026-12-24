# Checks for the lower bounds against forgers that redraw the oracle

These scripts check constants and proof steps in the [lower bounds for stateless random-oracle signatures](../../../notes/signing/signature-redraw-floors.md) and [their supplement](../../../notes/signing/signature-redraw-floors-anytime.md). Running `sh run.sh` writes every `.out` file in about seven minutes, and stops with an error if a check fails.

## Constants

- `constants.py` evaluates the constants in the proof of Corollary 7 on grids. Its last line is the logarithm of the constant hidden in the corollary's last claim, about 122.
- `checks/cell_sums.py` compares the sums for one cell in Lemma 10 and Theorem 13 with their bounds. It also evaluates $a(1-a)/(1+2a)$, the constant that the proof of Theorem 12 gives when $N$ is capped at $2^{a\lambda}$. The page takes $a=1/2$ and gets $1/8$, and the best cap gives 0.134.
- `checks/consistency.py` confirms on a grid that the forgers of Theorems 12 and 13 never beat the security that Proposition 22 proves for the subset tree. A negative logarithm in its output means that they do not.
- `checks/few_signatures.py` evaluates the finite form of the supplement's Theorem B beside the trees of its Proposition B′, and confirms that the lower bound never exceeds them. It also gives a lower bound on the number of signatures that the forger of Theorem A asks of one such tree.
- `checks/finite_sizes.py` evaluates Corollaries 7 and 9 and Theorems 12, 16, 19 and 20 at level 128 for $2^{64}$ signatures, with a grid search over the free parameters. Alongside these it prints the costs of a chain tree and of a single slot, together with the group size and the number of signatures for which Proposition 23 is proved at the shapes of SLH-DSA and SHRINCS.

## Proof steps on toy schemes

The other scripts use tiny schemes, mostly random ones, whose oracles can be enumerated. With at most ten cells, some of the bounds are far from tight, so these tests can catch only gross errors.

Most figures are the largest ratio of a quantity to its bound, and agree with the proof if they are at most 1, up to rounding. A *control* deliberately drops a term of the proof, to see whether the test notices, so a control may exceed 1.

| Script in `checks` | What it checks | Its controls |
|-|-|-|
| `verifier_calls.py` | Section 4: $\mathbb{E}X\le 1$ for the code of ranks, and $`\beta_i\le\beta_i^{*}`$ | `control` |
| `schemes.py` | Section 5: Lemma 11 (`tail`, `pinbound`, `notfun`), $\mathbb{E}X\le 1$ (`EX`, `EX1`) and inequality (1) (`violations`) | `c1`, `c2`, `ctlT`, `ctlU` |
| `pinned_steps.py` | Lemma 11 for a single step, also on a scheme in which a private cell points to a shared one | `control`, `ctlU`; see below |
| `forger.py` | Section 5: planting and one try, simulated. The counts `rejects` and `disagree` should be 0 | The lines `ctl 1` and `ctl 2` |
| `length_adaptive.py` | Section 6: the moments of pinned cells, and $\mathbb{E}X\le 1$ | `ctl` |
| `length_deterministic.py` | Section 7: Lemma 18, and the two inequalities of Theorem 19 | `ctl` |

In `schemes.out`, the first group holds maxima and the second counts cases. The control `c1` leaves the pinned cells out of the code's length, and `c2` leaves out the shown cells. `EB` is the expected number of pinned cells, and is not a ratio.

In `pinned_steps.out`, each triple on the first line is a ratio, its control and the error in Fact 1. Each bracketed list holds `EX`, `EX1`, `c1`, `c2`, and the left side of (1) minus its right side.
