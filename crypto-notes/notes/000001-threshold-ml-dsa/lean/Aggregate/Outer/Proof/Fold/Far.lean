import Aggregate.Outer.Statement.Fold

open Polynomial

namespace Aggregate.Iop

variable {E : Type} [Field E] {T nz : ℕ}

theorem sumAt_foldTuple (zy : E × E) (r β : E) (W : Fin (T + T) → E[X]) :
    sumAt zy (foldTuple r β W) =
      (1 + r) * sumAt zy (lo W) + (r + β * zy.1) * sumAt zy (hi W) := by
  unfold sumAt foldTuple
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem one_add_ne_zero [CharP E 2] {r : E} (hr : r ≠ 1) : 1 + r ≠ 0 := by
  intro h
  apply hr
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  linear_combination h - h2

theorem far_step [CharP E 2] {z S₁ S₂ c₁ c₂ r β r' β' : E} (hr : r ≠ 1)
    (hmiss : ¬ (S₁ = c₁ ∧ S₂ = c₂))
    (h : (1 + r) * S₁ + (r + β * z) * S₂ = (1 + r) * c₁ + (r + β * z) * c₂)
    (h' : (1 + r') * S₁ + (r' + β' * z) * S₂ = (1 + r') * c₁ + (r' + β' * z) * c₂) :
    (r - r') + z * ((1 + r') * β - (1 + r) * β') = 0 := by
  have hd : S₂ - c₂ ≠ 0 := by
    intro h0
    have e₂ : S₂ = c₂ := sub_eq_zero.mp h0
    have h1 : (1 + r) * (S₁ - c₁) = 0 := by
      rw [e₂] at h
      linear_combination h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact one_add_ne_zero hr h2
    · exact hmiss ⟨sub_eq_zero.mp h2, e₂⟩
  have key : (S₂ - c₂) * ((r - r') + z * ((1 + r') * β - (1 + r) * β')) = 0 := by
    linear_combination (1 + r') * h - (1 + r) * h'
  exact (mul_eq_zero.mp key).resolve_left hd

theorem far_pair_unique [CharP E 2] {pt : Fin nz → E × E} {b₁ b₂ : Fin nz → E}
    {W : Fin (T + T) → E[X]} (hz : Distinct pt) (hfar : ¬ Near pt b₁ b₂ W) {d d' : E × E}
    (hr : d.1 ≠ 1) (hd : MeetsV pt b₁ b₂ d.1 d.2 (foldTuple d.1 d.2 W))
    (hd' : MeetsV pt b₁ b₂ d'.1 d'.2 (foldTuple d'.1 d'.2 W)) : d = d' := by
  obtain ⟨s, s', hs, hs', hne⟩ :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mp (not_le.mp hfar)
  have step : ∀ k, ¬ (sumAt (pt k) (lo W) = b₁ k ∧ sumAt (pt k) (hi W) = b₂ k) →
      (d.1 - d'.1) + (pt k).1 * ((1 + d'.1) * d.2 - (1 + d.1) * d'.2) = 0 := by
    intro k hk
    have a := hd k
    have a' := hd' k
    rw [sumAt_foldTuple] at a a'
    exact far_step hr hk a a'
  have e₁ := step s hs
  have e₂ := step s' hs'
  have hzz : (pt s).1 - (pt s').1 ≠ 0 := sub_ne_zero.mpr fun h => hne (hz h)
  have hB : (1 + d'.1) * d.2 - (1 + d.1) * d'.2 = 0 := by
    have : ((pt s).1 - (pt s').1) * ((1 + d'.1) * d.2 - (1 + d.1) * d'.2) = 0 := by
      linear_combination e₁ - e₂
    exact (mul_eq_zero.mp this).resolve_left hzz
  have hA : d.1 = d'.1 := by
    rw [hB, mul_zero, add_zero] at e₁
    exact sub_eq_zero.mp e₁
  have hβ : d.2 = d'.2 := by
    have : (1 + d.1) * (d.2 - d'.2) = 0 := by
      rw [← hA] at hB
      linear_combination hB
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (one_add_ne_zero hr))
  exact Prod.ext hA hβ

theorem far_subsingleton [CharP E 2] {pt : Fin nz → E × E} {b₁ b₂ : Fin nz → E}
    {W : Fin (T + T) → E[X]} (hz : Distinct pt) (hfar : ¬ Near pt b₁ b₂ W) :
    Set.Subsingleton
      {d : E × E | d.1 ≠ 1 ∧ MeetsV pt b₁ b₂ d.1 d.2 (foldTuple d.1 d.2 W)} :=
  fun _ hd _ hd' => far_pair_unique hz hfar hd.1 hd.2 hd'.2

theorem fold_far : FoldFarStmt := by
  intro E _ _ _ T nz pt b₁ b₂ W hz hfar
  exact (Set.ncard_le_one (Set.toFinite _)).mpr
    fun d hd d' hd' => far_subsingleton hz hfar hd hd'

end Aggregate.Iop
