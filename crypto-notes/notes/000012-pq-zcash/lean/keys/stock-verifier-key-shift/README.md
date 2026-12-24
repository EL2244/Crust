# Lean proofs for key shifts under the standard ML-DSA verifier

These files prove the arithmetic in [Unlinkable keys that the standard ML-DSA verifier accepts](../../../notes/keys/stock-verifier-key-shift.md): rounding, the short vector extracted from a forgery, and rejection sampling. The games, probability bounds and encodings are argued on paper. Rounding is that of FIPS 204 in [note 000014](../../../../000014-standards/), [read on integers](../../shared/standards/Words/Rounding.lean), at $q=8380417$, $\gamma_2=261888$ and $d=13$, which ML-DSA-65 and ML-DSA-87 share. All names are in the namespace `RoundingExtraction`.

## MlDsaRounding.lean

| Theorems | What they show |
| --- | --- |
| `decomp`, `decomp_unique`, `hi_congr` | The fibers of HighBits (Lemma 9). |
| `hi_stable_small_add`, `hi_eq_diff_bound`, `useHint_residue_bound`, `useHint_flag_ne`, `hint_correct_lt` | Lemma 9(a) to (e). By `useHint_residue_sharp`, the bound in (c) for a set hint is attained. |
| `p2r` | The ranges of Power2Round, and that its two parts recompose the input. |
| `shift_generic`, `extract_generic`, `trial_public` | For any linear map, a shift preserves the verifier's equation and can be undone in a forgery, and $Ay-cs_2=Az-ct$. |
| `extract_mldsa` | The vector $(z'-cr,\ ce-u)$ of Lemma 10 solves the equation under $t$ and meets the norm bounds, in any ring with $q=0$ and $x^n=-1$. It uses `ev_nmul` and `nmul_bound` for the negacyclic product, and `resid_spec` for $u$. |
| `extract_87` | The same in $\mathbb{Z}_q[X]/(X^{256}+1)$ with the ranges of set 87, where the bounds are 731,527 and $\zeta-\beta$. By `ev_xq_surj` its hypotheses can be met, and by `ev_xq_eq_zero` its equation fixes every coefficient modulo $q$. |
| `single87`, `single65`, `multi87`, `multi65` | The largest shifts that Theorem 1 (`single`) and Theorem 2 (`multi`) allow. |
| `cap_box` | The cap, plus the largest possible contributions of the shift and of a secret, equals ML-DSA's own bound on a response. |
| `consts` | The values of the constants, with $B=3456$ for set 87. |
| `point_public` | In each coefficient, an accepted trial's commitment can be recomputed from public values. |

## BoxRejection.lean

| Theorems | What they show |
| --- | --- |
| `box_exact`, `box_key_free`, `box_rate`, `trial_exact` | For a fixed challenge, rejection from a box is exact, and a trial depends on the secret only through the unrounded key $t$ (Lemma 11). By `box_needs_margin`, this fails for a shift beyond the margin. |
| `halve_range`, `halve_two_to_one`, `halve_exact` | Halving maps ML-DSA's mask range two-to-one onto the halved range, so halved masks are uniform. |
| `johnson` | The inequality in Lemma 4(ii). |

## RoundingRun.lean

This file prints a checksum of the rounding functions over every residue. That checksum equals the one in [`rounding.out`](../../../code/keys/stock-verifier-key-shift/reference/rounding.out). The functions that produced that file verify signatures from an unmodified ML-DSA signer.
