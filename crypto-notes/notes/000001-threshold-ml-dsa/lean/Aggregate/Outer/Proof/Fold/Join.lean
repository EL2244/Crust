import Aggregate.Outer.Proof.Fold.Fold
import Aggregate.Outer.Proof.Fold.JoinSteps
open Compressed

open Polynomial

namespace Aggregate.Iop

theorem join_value : JoinValueStmt := by
  intro E _ _ T u W claim r β hclaim
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hval : value u W = ∑ t, lo u t (lo W t) + ∑ t, hi u t (hi W t) := by
    unfold value lo hi
    exact Fin.sum_univ_add _
  rw [← hclaim, hval]
  simp only [value, foldWeight, foldTuple, FoldProof.column_value, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [newClaim, LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  generalize ∑ t, lo u t (lo W t) = gU
  generalize ∑ t, lo u t (hi W t) = fU
  generalize ∑ t, lo u t (X * hi W t) = xU
  generalize ∑ t, hi u t (lo W t) = gV
  generalize ∑ t, hi u t (hi W t) = fV
  generalize ∑ t, hi u t (X * hi W t) = xV
  linear_combination (-(r * fV)) * h2

theorem join_meets : JoinMeetsStmt := by
  intro E _ T nz pt b₁ b₂ W r β h s
  rw [sumAt_foldTuple, (h s).1, (h s).2]

theorem join_row : JoinRowStmt := by
  intro E _ N T xs w W r β x h t
  simp only [foldTuple, foldWord, lo, hi, eval_add, eval_mul, eval_C, eval_X, h]

namespace JoinProof

theorem chance_le_one {Ω : Type} [Fintype Ω] (S : Set Ω) : chance S ≤ 1 := by
  unfold chance
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h := Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
  exact_mod_cast h

end JoinProof

end Aggregate.Iop
