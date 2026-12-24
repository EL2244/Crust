import Shared.Gauss.Lemmas.RimeCDefsGraupel

open Finset Matrix
open scoped BigOperators

namespace Shared.MldsaGraupel.Rime.C
open Common.Smoothing (nega rmul)

set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

lemma nega_apply (a : Fin 256 → ℝ) (i j : Fin 256) :
    nega a i j = if j ≤ i then a (i - j) else -a (i - j) := rfl

lemma neg_le_sub_iff {i j : Fin 256} (hj : j ≠ 0) : (-j ≤ i - j) ↔ i < j := by
  have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
  rw [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_neg', Fin.val_sub]
  have hi := i.isLt
  have hjl := j.isLt
  omega

lemma corr_term (g x : Fin 256 → ℝ) (i j : Fin 256) :
    x i * (nega g i j * x j) = nega x (i - j) (-j) * conj x (-j) * g (i - j) := by
  have e1 : i - j - -j = i := by rw [sub_neg_eq_add, sub_add_cancel]
  rw [nega_apply, nega_apply, e1]
  unfold conj
  by_cases hj : j = 0
  · subst hj
    simp
    ring
  · have hn : -j ≠ 0 := neg_ne_zero.2 hj
    rw [if_neg hn, neg_neg]
    by_cases h : i < j
    · have h1 : -j ≤ i - j := (neg_le_sub_iff hj).2 h
      have h2 : ¬ j ≤ i := not_le.2 h
      rw [if_pos h1, if_neg h2]
      ring
    · have h1 : ¬ (-j ≤ i - j) := fun h' => h ((neg_le_sub_iff hj).1 h')
      have h2 : j ≤ i := not_lt.1 h
      rw [if_neg h1, if_pos h2]
      ring

theorem corr_all (g x : Fin 256 → ℝ) : Q g x = ∑ m, rmul x (conj x) m * g m := by
  have lhs : Q g x = ∑ j, ∑ i, x i * (nega g i j * x j) := by
    unfold Q
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_comm
  have rhs : ∑ m, rmul x (conj x) m * g m = ∑ k, ∑ m, nega x m k * conj x k * g m := by
    unfold rmul
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  rw [lhs, rhs]
  symm
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256)) (fun k => ∑ m, nega x m k * conj x k * g m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight j) (fun m => nega x m (Equiv.neg (Fin 256) j) *
    conj x (Equiv.neg (Fin 256) j) * g m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (corr_term g x i j).symm

end Shared.MldsaGraupel.Rime.C
