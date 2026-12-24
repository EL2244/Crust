import LowerBounds.Reject.Masked.Counts.Proof.Defs
import LowerBounds.Reject.Masked.Proof.Shifts
/-! # The chain value between test vectors and solutions -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Real Finset
open scoped InnerProductSpace

namespace Value
variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}
  {Ξ : Fin T → Euc (Fin M ⊕ ι)}

/-- The difference of two averages is a projection. -/
theorem step_step (hX : X.Ok a) (r : ℕ) (j h : Fin T) :
    ∑ i, (X.avg r i h - X.avg (r + 1) i h) * (X.avg r j i - X.avg (r + 1) j i) = X.avg r j h - X.avg (r + 1) j h := by
  have e1 := Shifts.avg_avg hX (le_refl r) h j
  have e2 := Shifts.avg_avg hX (le_refl (r + 1)) h j
  have e3 := Shifts.avg_avg hX (Nat.le_succ r) h j
  have e4 := Shifts.avg_avg hX (Nat.le_succ r) j h
  have e : ∀ i, (X.avg r i h - X.avg (r + 1) i h) * (X.avg r j i - X.avg (r + 1) j i) =
      X.avg r j i * X.avg r h i - X.avg (r + 1) j i * X.avg r h i - X.avg (r + 1) h i * X.avg r j i +
        X.avg (r + 1) j i * X.avg (r + 1) h i := fun i => by
    rw [X.avg_symm r i h, X.avg_symm (r + 1) i h]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib]
  rw [e1, e2, e3, e4, X.avg_symm (r + 1) h j]; ring

/-- The differences over all levels sum to the identity. -/
theorem sum_whole (hX : X.Ok a) (w : Fin T → Euc (Fin M ⊕ ι)) (k : Fin T) :
    ∑ r : Fin (L + 1), ∑ i, (X.avg r i k - X.avg (r + 1) i k) • w i = w k := by
  rw [sum_comm]
  simp_rw [← sum_smul]
  have one : ∀ i, ∑ r : Fin (L + 1), (X.avg r i k - X.avg (r + 1) i k) = if i = k then 1 else 0 := fun i => by
    rw [Chain.sum_steps fun r => X.avg r i k, X.avg_last le_rfl, sub_zero]
    have := Chain.avg_flat hX (r := 0) (s := 0) le_rfl (u := EuclideanSpace.single k 1)
      (Chain.flat_zero hX ▸ Submodule.mem_top) i
    simpa [Pi.single_apply] using this
  simp [one]

/-- The squared length of the shifts is the sum over the levels. -/
theorem sum_parts (hX : X.Ok a) {ξ : Fin (L + 1) → Fin T → Euc (Fin M ⊕ ι)} (h1 : ∀ h, Ξ h = ∑ r, ξ r h)
    (h2 : ∀ (r : Fin (L + 1)) h, ξ r h ∈ X.span (r + 1) ∧ ∀ J, X.level J ≤ r → ∀ i ∈ X.miss J,
      ⟪X.padded J, ξ r h⟫_ℝ = X.avg r i h - X.avg (r + 1) i h) : ∑ h, ‖Ξ h‖ ^ 2 = ∑ h, ∑ r, ‖ξ r h‖ ^ 2 := by
  have e : ∀ (r : Fin (L + 1)) h, ∑ i, (X.avg r i h - X.avg (r + 1) i h) • ξ r i = ξ r h := fun r h => by
    refine sub_eq_zero.1 (X.eq_zero_of_inner (Submodule.sub_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h2 r i).1) (h2 r h).1) fun J hJ => ?_)
    obtain ⟨j, hj⟩ := (hX.1 J).1
    have hJ' : X.level J ≤ r := Nat.lt_succ_iff.1 hJ
    simp only [inner_sub_right, inner_sum, real_inner_smul_right, fun i => (h2 r i).2 J hJ' j hj]
    rw [step_step hX, sub_self]
  have := Shifts.sum_norm_sq hX ξ
  simp only [e] at this
  simpa only [h1] using this

/-- Any vectors with the right products are no shorter than the shifts. -/
theorem le_of_products (hX : X.Ok a) (h : X.Shift Ξ) (y : Fin (L + 1) → Fin T → Euc (Fin M ⊕ ι))
    (hy : ∀ (r : Fin (L + 1)) h J, X.level J ≤ r → ∀ i ∈ X.miss J,
      ⟪X.padded J, y r h⟫_ℝ = X.avg r i h - X.avg (r + 1) i h) : ∑ h, ‖Ξ h‖ ^ 2 ≤ ∑ h, ∑ r, ‖y r h‖ ^ 2 := by
  obtain ⟨ξ, h1, h2⟩ := h
  rw [sum_parts hX h1 h2]
  refine sum_le_sum fun k _ => sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Shifts.eq_proj X (y := y r k) (h2 r k).1 fun J hJ => ?_]
  · exact Submodule.norm_starProjection_apply_le _ _
  · obtain ⟨j, hj⟩ := (hX.1 J).1
    rw [(h2 r k).2 J (Nat.lt_succ_iff.1 hJ) j hj, hy r k J (Nat.lt_succ_iff.1 hJ) j hj]

end Value

theorem dualBound_holds : DualBound := by
  rintro T M L ι _ _ X a Ξ x i hX ⟨ξ, h1, h2⟩ hx hi
  rw [Value.sum_parts hX h1 h2, sum_comm]
  refine sum_le_sum fun k _ => sum_le_sum fun r _ => ?_
  have e : ∑ J, x r k J * (X.avg r (i J) k - X.avg (r + 1) (i J) k) = ⟪∑ J, x r k J • X.padded J, ξ r k⟫_ℝ := by
    rw [sum_inner]
    refine sum_congr rfl fun J _ => ?_
    rw [real_inner_smul_left]
    rcases le_or_gt (X.level J) r with hJ | hJ
    · rw [(h2 r k).2 J hJ _ (hi J)]
    · rw [hx r k J hJ, zero_mul, zero_mul]
  have := sq_nonneg ‖∑ J, x r k J • X.padded J - ξ r k‖
  rw [norm_sub_sq_real] at this
  rw [e]; linarith

end LowerBounds.Reject.Masked.Counts
