# Lean proofs for "Mask, then shift"

These files formalize the core of [the page on abort-safe linear PIR](../../../notes/delivery/abort-safe-linear-pir.md). Distributions are real weights on finite types, and a server is any family of such distributions. Ideal clients run the check. Circuit sizes, hash functions and the LWE box are outside the model. All names are in the namespace `MaskShift`.

| On the page | In Lean | Hypotheses |
| --- | --- | --- |
| Lemma 1 | `mask` | A bound on the bias |
| Lemma 2 | `Late.late` | The bound of Lemma 1, and hiding against five named distinguishers. `counts` shows that none calls any part of the process more than four times |
| Theorem 1, one session | `session_safe`, `Sess.true_or_abort` | Exactness in both games, bias and hiding |
| Theorem 1, many sessions | `Many.safe` | A fixed schedule that interleaves the clients' messages, public parameters drawn once for all sessions, and the hypotheses for one session in each hybrid, with those parameters among what its box makes public. `Many.link` proves that neighboring hybrids are the two views of one session, and `overlap` is a schedule in which two sessions overlap |
| Two needs look alike | `two_needs` | Those for one session, for each need, and a server that is not helped by the values released |
| Honest servers seldom meet an abort | `Sess.live` | Exactness and a correct box |
| The bias of family (a) with uniform r' and with tensors, of family (c), and of several tables under one secret | `biasA`, `biasT`, `biasC`, `bias_pi` | The definitions of the families. For `biasC`, a list of monic irreducible polynomials of degree e+1 whose product has degree at most D, with the need's subspace containing every table whose entries are all multiples of that product. For `bias_pi`, a common bias bound for each table's marginal. `commA` and `commC` relate the two maps of a family |
| Lemma 3, true root | `Server.exact_true` | The distance of the code, places that are spread (`Spread`), and a bound on the probability that a false column passes its path |
| Lemma 3, any root | `Server.exact_any` | The same, for columns fixed before the shift, and the proximity gap for them (`Server.Gap`) at a radius of at most half the distance |
| Theorem 1 with Lemma 3 | `Server.safe` | Exactness and hiding |

In the last three rows the family is (a) with uniform r', the server is arbitrary, and the client draws the places to open after the server's reply. Places are spread if they miss a set of columns no more often than independent uniform places do. This holds for independent places (`miss`) and for distinct ones, which the prototype draws (`miss_distinct`), and fails for a place fixed in advance (`not_spread`). The table, the columns and the path test are read from the server's state before the shift, so they may depend on the box's public parameters. The distinguishers run the server, the other clients and the advice, as on the page, and Lean counts their calls but not their cost.

**At the prototype's parameters.** Take p = 61,441, J = 5, the Reed–Solomon code of length 61,440 and distance 32,769 (`code_dist`), 92 columns, independent or distinct (`places`), and a box that hides perfectly (`publicBox`), with public parameters of any distribution and a decryption that may be any function of the mask. Under a true root, every server's advantage is at most 2^-39 plus twice the collision term (`at_parameters`). That term is zero for a path test that accepts only the true column (`at_parameters_ideal`), and the honest server, whose table may depend on the parameters, is never refused (`honest_passes`). Under any root, given the proximity gap at 16,384 errors, the bound is 3·2^-40 plus twice the collision term (`at_parameters_any`). `Many.ideal_safe` meets the hypotheses for many sessions, with clients that compare answers with the table itself, which may depend on the parameters.

**Broken variants lose.** With no subspace and nothing drawn to hide the shift, a server has advantage 1 − 1/|F| against a perfect box and an exact check (`unmasked_gap`). With no check, it has advantage 1 (`unchecked_gap`). A box that uploads its mask does not hide it (`clear_box`). Over the field of two elements the whole protocol meets the hypotheses (`toy_ok`), and a liar has advantage 1/4 (`toy_gap`).
