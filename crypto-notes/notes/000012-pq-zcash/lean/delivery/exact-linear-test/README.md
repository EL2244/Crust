# An exact linear test for many addresses under one lattice key

These files prove separate steps in the proof of Theorem 1 of [the page](../../../notes/delivery/exact-linear-test.md). Probabilities are over uniform values in finite types, except in the Markov step. Where it matters, p is a prime congruent to 5 modulo 8, k is a power of two, and 5p < q. The predicate `Ok` says that Addr does not output ⊥. All names are in the namespace `ExactLinearTest`.

| Step | Theorems |
| --- | --- |
| Lemma 2, with the factorization of Z^k + 1 | `digits_indep`, `join_inj`, `form_uniform`, `form_singular`, `two_factors` |
| Rounding one coefficient | `Rd_uniform`, `Rd_lt`, `Lf_bij`, `Lf_Rd` |
| The two identities for x and x_0, and the bounds on θ' and ξ | `star`, `aimed_ring`, `theta_bound`, `xi_le` |
| A witness that names an issued pair passes every admitted set, given the norm bounds | `aimed_complete` |
| Given `Ok`, β and h, the digits γ are uniform among the values with Φ_γ invertible, the remainder ρ is uniform on the inner range, and the two are independent | `view_indep` |
| The volume term, for an issued label with an altered tag and for a label that was not issued | `point_mass`, `issued_label`, `unissued_label`, and in the ring `issued_label_ring`, `issued_view_ring`, `unissued_label_ring` |
| Leftover hashing, for pools sampled in advance, and its 2^-257 per row | `pools_leftover`, `pools_number`, `card_module` |
| The Markov step, for pairwise independent centered noise of bounded variance: the mean square, the larger set, and the factor of 2 | `shadow_markov`, `passes_noise`, `doubling` |

**Instances.** The events conditioned on are not empty (`inner_pos`, `view_pos`, `ok_exists`), every tag has a rival (`other_exists`), and Gaussians meet the condition on noise (`noise_instance`). `joint` meets the hypotheses of `aimed_complete` for all parameters, at rank 1 with the secret and the errors equal to 1.

At the page's parameters (p = 101, q = 2^27, k = 32), the least cube with the radius R_1 is admitted (`admitted_instance`). Counting points in the enclosing box, the volume term for that set is below 2^-144 in form (a) and 2^-123 in form (b) (`ring_instance`). So in form (a), with uniform samples, no function of β and h passes under another tag more often than 2^-144 (`issued_instance`).

`Axioms.lean` prints the axioms that the theorems use. The games, the oracles, the Module-LWE steps, the tail bounds and the composition of these steps are argued on the page, as is everything from Theorem 3 on.
