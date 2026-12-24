# Private batch lookup in Lean

These files check the algebra and the counting behind [private batch lookup from one lying server](../../../notes/delivery/private-batch-lookup.md). The lattice ring has polynomials modulo $x^n+1$, with $n$ a power of two and coefficients in any commutative ring, and the codes work modulo 257. Probabilities are counts over finite sets, or sums over explicit distributions.

| On the page | What is proved | Theorems | Files in `LookupBox/` |
| --- | --- | --- | --- |
| Section 2 | Bytes are the units modulo 257, and multiplication by $Y$ moves bits | `res_range`, `res_half`, `bit_mulY` | `ByteCode` |
| Lemma 1(a) | In the exact code the sums determine the rows | `syndrome`, `unit_of_res`, `exact_code_pow`, `solveByte` | `CheckedPass`, `ByteCode`, `PackingVerdict` |
| Lemma 1(b) | In the sparse code they rarely fail to, at a slightly looser bound: for a fixed set of rows, for its subsets, and for a few rows picked among many | `sparse_regular`, `rowsR`, `solve_enc`; `Sing.mono`; `Sing.pick`, `picked`, `short_passes` | `SegmentedCode`, `RegularSegmentedCode`, `SaltedPicks` |
| Lemma 2 | The identity and the norm bound | `row_mask`, `MW_E`, `identity`; `Ranges.norm_s`, `Ranges.norm_S`, `groups`, `beta_closed53` | `BuildRelation`, `PackingVerdict`, `Caps` |
| Build | Every table has digits in range | `build_int` | `PackingVerdict` |
| Theorem 1(a) | Given the identity of Lemma 2, a solver for the rows asked, coded sums of size at most $gp/2$ for the threshold $\Delta/2-g$, and a check that the true rows pass: the verdict on any reply, unless the decoded rows are false and pass the check | `verdict`, `box_verdict`, `enc_le` | `CheckedPass`, `PackingVerdict`, `SegmentedCode` |
| Theorem 1(b) | For fixed $W$ and $\Gamma$, with the part of $\Gamma$ for each secret of norm at most $\beta$, and for ideal samplers whose widths meet the theorem's condition, the views differ by the advantages of $2k$ named reductions and a statistical term; the upload, the widths and Lemma 2 meet the hypotheses | `gauss_step`, `hint_hiding`; `w_layers`, `N_split`, `matrix_N`, `ok_s`, `ok_S`, `widths`, `eps8` | `GaussianStep`, `Hiding`, `Join` |
| Theorem 2 | The rows of Files that can hold a key | `prefix_rows` | `PrefixRows` |
| Theorem 3 | The test on random vectors, and that the link's equations give the identity | `fold_le`, `fold_id`, `rows_suffice`, `row_coeff`, `int_row` | `RowTableTests`, `TieRows` |
| Theorem 3 | The field of $2^{127}$ elements, the equations in the exponent, and the automorphisms | `K_field`, `g_inj`; `plane_range`, `tower`, `false_rows`; `Z_eq`, `tau_eval`, `two_values`, `T_forced`, `xi_sound` | the same |
| Lemmas 3 to 5 | Steps: rounds, trees and powers; moved bits and carries; the change of field and the ring switch | `round_le`, `mle_le`, `mle_layer`, `mle_leaf`, `frob_claim`; `moved`, `aut_eq`; `lift_deg`, `proj_sound`, `moore` | `RowTableTests` |
| Lemma 7 | Steps: the product test, the opened digests, and trees with absent subtrees | `multiset_vec_le`, `gadget_multiset`, `masked_tree_binds` | `RowTableTests` |
| Theorem 9 | The count of served sets, the lower bound, its case of degree 1, and the error of a decoder on an unserved position | `served_count`, `floor`, `sqrt_law`, `unserved` | `SquareRootFloor` |
| Theorem 10 | The true reply, the independence of the rounding, and the count of false replies | `true_phase`, `unmask`, `true_ok`; `split`; `unit_check` | `IdealNormPacking` |

These are separate statements, which the page assembles on paper. Computational assumptions, oracles, extractors, samplers, tail bounds and running time are outside the model. A solver here is any inverse of the coding. `Axioms.lean` prints the axioms of all the theorems.

## Values

`beta_caps` evaluates the norm bound at the tie's ranges, for at most 16 passes and tables of up to $2^{38}$ nonzero entries. It gives $\beta\le 5.5\cdot 10^{10}$ for $(K,k)=(384,4)$, and $5.4\cdot 10^{10}$ for $(512,8)$, both below $2^{35.7}$, and $1.03\cdot 10^{11}$ for $(2048,8)$, below $2^{36.6}$. `short_passes` gives $2^{-49}$ and $2^{-53}$ for any 4 rows of the two sizes of Tags, and $2^{-49}$ and $2^{-47}$ for any 16 rows of an epoch tree of $2^{17}$ or $2^{18}$ rows.

## Instances and failing variants

`Instances` shows that the hypotheses hold together at the page's parameters, and that the definitions exclude what they should.

- `q0_spec`: the modulus is a prime of the stated form.
- `box_instance`, `sparse_instance`: take one pass in the exact or the sparse code, with at most $K$ panels in whole groups and at most $2^{38}$ coded bytes, laid out in any order. For all masks, every table has a build (`Rel`) within the ranges of `beta_caps` (`Ranges`, and so `Hyp`). A client that asks for a solvable set of no more rows than slots, and whose check passes on the true rows alone, accepts a reply if and only if noise and shift lie under the threshold. `shapes` shows that the shapes listed in [`fixed.py`](../../../code/delivery/private-batch-lookup/costs/fixed.py) meet these limits.
- `ok_instance`: the matrix $\Gamma_0$ of such a build has norm at most the value that `beta_caps` gives for its $(K,k)$. `box_closed` states the build, the ranges and the matrix together, with no hypothesis, at the shape of Bodies for 3 payments per second.
- `threshold_sharp`, `rounding_leaks`: the threshold matches the page's placement, and whether rounding alone succeeds or fails depends on which rows are asked.
- `view_two`, `hiding_instance`: the view of Theorem 1(b) written out for two secrets, and its statistical term $4\cdot 2^{-144}\dim x$.
- `unsolvable_le`, `fail_of_same`: Lemma 1(b) for rows of bytes at sizes 56 and 120, and a pair of rows that cannot be solved.
- `vandermonde_serves`, `not_served`: a code with $d=1$, $a=N$ and $r=Q$ that serves every set, and a reply that does not serve one.
- `unit_instance`: the example after Theorem 10.

True values pass the tests of the link (`rows_of_rel`, `true_row`, `xi_complete`, `proj_complete`).

## Names

In the files, a *block* is a panel, the *segmented* code is the sparse code, a *coin* is a row's slot and power in one band or a challenge of the link, *singular* means unsolvable at some root, and the matrix `N` is $\Gamma$. The variable `mask` in `box_verdict` is the hint.
