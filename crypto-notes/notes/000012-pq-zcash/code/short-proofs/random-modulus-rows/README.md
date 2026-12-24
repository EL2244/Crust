# Naming Reed–Solomon rows by a random modulus

These scripts compute the errors and sizes in Section 7 of [the page](../../../notes/short-proofs/random-modulus-rows.md), and check its algebra on small fields. Run each with `python3 NAME.py` in its own folder. `NAME.out` is its output.

**Errors and sizes.** Challenges are taken to be exactly uniform.

- `table.py` gives the errors and proof sizes of the page's parameter sets and a few neighbors, for several sizes of witness, and the sizes with a sumcheck in two variables. It also gives the number of separate values that could replace the modulus, and what the same openings would be worth at half the distance and at the Johnson bound, both for the response's code, of degree below $d=k+\delta$. The page's small witness is "6 blocks", and its large one is "K 256".
- `strata_sets.py` gives sets with 116 bits at $\zeta$, among them those of [the flat design's joint format](../../../notes/systems/flat-parameter-set.md), each at $s-1$ and $s$.
- `errors.py` and `sizes.py` are their modules. The first evaluates the three errors in exact arithmetic. The second finds the least $s$, and counts bytes and hash calls.

A line of errors starts with $n$, $t$, $\mu$, $H$, $A$, $r+1$, $s$ and $\mathsf{d}$, and ends with the three errors in bits, rounded down. In the code, $H$ is `k0`, $r+1$ is `rho` and $\mathsf{d}$ is `wp`.

**Comparisons.**

- `checks/multipliers_tuned.py` sizes the retuned baseline, in floating point. Its lines marked "uniform" charge seeded multipliers the error of uniform ones, and so are estimates.
- `checks/projected_quotients.py` gives the baseline's errors, and the errors and sizes of the projected-quotient test, in floating point.
- `checks/products.py` estimates the field products of a check, a validator's fold, the prover and the decoder, and counts the bytes of challenges.
- `transposed.py` evaluates a polynomial at the opened points by transposed transforms, and counts the products.

**A prover.** Both [the prototype of the flat design's wallet proof](../shorter-proofs-priced/payment-build/) and [the logged design's wallet prover](../../shared/group-proof/) implement the test.

**Algebra on small fields.** These run on honest or uniformly random rows, so they test identities and ranks rather than soundness.

- `checks/identities.py` checks the identities, degrees and ranks in the proofs.
- `checks/mask_rank.py` checks the rank in Lemma 4, and shows that it can drop when the challenges are not plain or $2s+t>k$.
- `checks/view_rank.py` checks the rank of the masks on the whole view.
