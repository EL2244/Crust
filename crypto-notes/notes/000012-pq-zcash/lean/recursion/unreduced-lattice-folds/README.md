# Exact witnesses from unreduced lattice folds

These files check algebraic and counting steps in Theorems 1 to 3 of [the page on unreduced lattice folds](../../../notes/recursion/unreduced-lattice-folds.md), one file for each theorem. They do not model the protocols, the extractors, the probability bounds or the quantum reduction. A *view* is the fraction that an extractor gets by dividing the difference of two responses by the difference of their challenges.

## Positivity (Lemma B.5 and Theorem 1)

`LaurentPositivity.lean`, in namespace `LaurentIntegrality`, shows that the test for bits also removes denominators.

- `laurent_integrality` takes views with a common denominator, each of whose irreducible factors has a root on the unit circle. If the quadratic form of the test, with positive integer weights, is an integer Laurent polynomial, then so is every view. Its main step is `positivity_step`. The variant `laurent_integrality_frac` works in the field of fractions, and `laurent_integrality_rat` lets the form have rational coefficients.
- `ct_lemma` takes integral views and 0/1 indicators. The form's constant term is nonnegative, and is zero exactly when every coefficient of each view is 0 or that of its indicator.
- `form_vanishing_integral_bits` combines the two, for one polynomial garbage term and an offset with no constant term. This is case (iii) in the proof of Theorem 1, with the families of garbage terms summed.
- `one_class` is case (i): two challenges with the same label are congruent modulo each prime factor of a view's reduced denominator.
- `cross_nonzero` shows that nothing wraps around: a nonzero polynomial of degree below that of a monic $f$, with coefficients below $q$ in absolute value, stays nonzero modulo $(q,f)$.
- `landau_step` is the inequality $|ug|\ge M(g)$ for monic $u$, which bounds the Gram–Schmidt norms in Lemma B.1(a).
- `root_off_circle` and `rational_garbage` are counterexamples: the roots must lie on the circle, and the garbage term must be a polynomial.

## Division (Lemmas D.1(b) and D.3, for Theorem 2)

`TernaryDivision.lean`, in namespace `TernaryDivision`, treats views whose denominator has coefficients in $`\{0,\pm 1\}`$.

- `exists_div` and `growth` show that long division stays in the integers, and that each step at most doubles the coefficients.
- `reading_iff` says when a view, read in any integral domain, is a polynomial of low degree, and `reading_eq` that it is then the quotient.
- `defect_bound` bounds the amount by which a quadratic equation can fail.
- `bad_primes_witness` counts the large primes at which something that is not a witness reads as one, from `few_primes` and `bad_primes`. `six_primes` is its instance at the parameters of section D.
- `false_reading_points` counts the points of an extension field at which a false reading agrees with the true one.

## The loss for the syndrome hash (Theorem 3)

Theorem 3 bounds the collapsing advantage for the plain syndrome hash by a loss factor times an advantage against learning parity with noise (LPN). `LpnKernel.lean`, in namespace `SyndromeLossScalars`, checks the identities between real numbers that give this factor.

- `loss_scalar_identities` and `kernel_product_inv_loss` show that the factors from the reduction's three steps multiply to the inverse of the loss.
- `loss_exp_bound` is the inequality $\mathsf{L}\le\mathsf{T}^{1-\mu}$ of the theorem.
