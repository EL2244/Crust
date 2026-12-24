import LowerBounds.Looks.Proof.Basic
/-! # The part of the key that a coalition lacks -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped BigOperators InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N T : ℕ}

/-- The part of `s` that is orthogonal to finitely many vectors. -/
theorem exists_part {ι : Type} [Finite ι] (f : ι → E) (s : E) :
    ∃ r : E, s - r ∈ Submodule.span ℝ (Set.range f) ∧ (∀ a, ⟪f a, r⟫_ℝ = 0) ∧ ⟪s, r⟫_ℝ = ‖r‖ ^ 2 := by
  set W := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have h := W.sub_starProjection_mem_orthogonal s
  refine ⟨s - W.starProjection s, by simp, fun a => h _ (Submodule.subset_span ⟨a, rfl⟩), ?_⟩
  have := h _ (W.starProjection_apply_mem s)
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, this, sub_zero]

/-- Bessel's inequality for an orthogonal family that may hold zero vectors. -/
theorem exists_rest {ι : Type} [Fintype ι] (η : ι → E) (h : ∀ a b, a ≠ b → ⟪η a, η b⟫_ℝ = 0) (φ : E) :
    ∃ ψ : E, (∀ x, (∀ a, ⟪η a, x⟫_ℝ = 0) → ⟪x, ψ⟫_ℝ = ⟪x, φ⟫_ℝ) ∧ ‖ψ‖ ^ 2 + ∑ a, ⟪η a, φ⟫_ℝ ^ 2 / ‖η a‖ ^ 2 = ‖φ‖ ^ 2 := by
  classical
  set P := ∑ a, (⟪η a, φ⟫_ℝ / ‖η a‖ ^ 2) • η a with hP
  have h1 : ⟪φ, P⟫_ℝ = ∑ a, ⟪η a, φ⟫_ℝ ^ 2 / ‖η a‖ ^ 2 := by
    simp only [hP, inner_sum, real_inner_smul_right]
    exact sum_congr rfl fun a _ => by rw [real_inner_comm]; ring
  have h2 : ‖P‖ ^ 2 = ∑ a, ⟪η a, φ⟫_ℝ ^ 2 / ‖η a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hP, sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left, inner_sum, sum_eq_single a (fun b _ hb => by rw [real_inner_smul_right, h a b hb.symm, mul_zero])
      (by simp), real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases h0 : ‖η a‖ = 0
    · simp [h0]
    · field_simp
  refine ⟨φ - P, fun x hx => ?_, by rw [norm_sub_sq_real, h1, h2]; ring⟩
  rw [inner_sub_right, hP, inner_sum, sum_eq_zero fun a _ => by rw [real_inner_smul_right, real_inner_comm (η a) x, hx, mul_zero], sub_zero]

namespace Sharing
variable (X : Sharing E N T)

/-- The values that the members of `U` hide, and one more vector for each set. -/
def listed (U : Sets N (T - 1)) (w : Sets N T → E) : {p : Sets N T × Fin N // p.2 ∈ p.1.1 ∧ p.2 ∈ U.1} ⊕ Sets N T → E :=
  Sum.elim (fun p => X.value p.1.1 p.1.2) w

theorem sum_value (S : Sets N T) (φ : E) : ∑ i ∈ S.1, ⟪X.value S i, φ⟫_ℝ = ⟪X.key, φ⟫_ℝ - ⟪X.miss S, φ⟫_ℝ := by
  rw [miss, inner_sub_left, sum_inner, sub_sub_cancel]

/-- The vector `ψ_U` and the numbers `ε_{S,U}` of a key that keeps `ρ`. -/
theorem exists_dual {ρ : ℝ} (hρ : 0 < ρ) (h : X.Keeps ρ) (U : Sets N (T - 1)) :
    ∃ (ψ : E) (ε : Sets N T → ℝ), (∀ S, ∀ i ∈ S.1, i ∈ U.1 → ⟪X.value S i, ψ⟫_ℝ = 0) ∧
      (∀ S, ∑ i ∈ S.1, ⟪X.value S i, ψ⟫_ℝ = 1 - ε S) ∧ (∀ S, ‖X.noise S U‖ = 0 → ε S = 0) ∧
      ρ ^ 2 * (‖ψ‖ ^ 2 + ∑ S, ε S ^ 2 / ‖X.noise S U‖ ^ 2) ≤ 1 := by
  obtain ⟨r, h1, h2, h3⟩ := exists_part (X.listed U fun S => X.miss S + X.noise S U) X.key
  have hr : ρ ≤ ‖r‖ := by
    have := h U (X.key - r) (Submodule.span_le.2 (by
      rintro _ ⟨p | S, rfl⟩
      · exact Submodule.mem_sup_left (X.value_seen _ _ _ p.2.1 p.2.2)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨S, rfl⟩)) h1)
    rwa [sub_sub_cancel] at this
  have r0 : ‖r‖ ≠ 0 := (hρ.trans_le hr).ne'
  obtain ⟨ψ, h4, h5⟩ := exists_rest (fun S => X.noise S U) (fun S S' => X.fresh_looks S S' U) ((‖r‖ ^ 2)⁻¹ • r)
  have same : ∀ S, ∀ i ∈ S.1, ⟪X.value S i, ψ⟫_ℝ = ⟪X.value S i, (‖r‖ ^ 2)⁻¹ • r⟫_ℝ := fun S i hi =>
    h4 _ fun S' => (X.fresh_secrets S' U).2.2 S i hi
  have look : ∀ S, ⟪X.miss S, (‖r‖ ^ 2)⁻¹ • r⟫_ℝ = -⟪X.noise S U, (‖r‖ ^ 2)⁻¹ • r⟫_ℝ := fun S => by
    rw [eq_neg_iff_add_eq_zero, ← inner_add_left, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (h2 (.inr S))
  refine ⟨ψ, fun S => -⟪X.noise S U, (‖r‖ ^ 2)⁻¹ • r⟫_ℝ, fun S i hi hU => ?_, fun S => ?_, fun S h0 => ?_, ?_⟩
  · rw [same S i hi, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (h2 (.inl ⟨(S, i), hi, hU⟩))
  · rw [sum_congr rfl (same S), sum_value, look, real_inner_smul_right, h3, inv_mul_cancel₀ (pow_ne_zero 2 r0)]
  · simp [norm_eq_zero.1 h0]
  · simp only [neg_sq]
    rw [h5, norm_smul, norm_inv, norm_pow, norm_norm]
    calc ρ ^ 2 * ((‖r‖ ^ 2)⁻¹ * ‖r‖) ^ 2 = ρ ^ 2 / ‖r‖ ^ 2 := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_left₀ hρ.le hr 2)

/-- If all misses lie in the view, a vector of length at most 1 reads the deviation of the key. -/
theorem exists_unit (U : Sets N (T - 1)) (h : ∀ S, X.miss S ∈ X.view U) :
    ∃ (ψ : E) (σ : ℝ), (∀ S, ∀ i ∈ S.1, i ∈ U.1 → ⟪X.value S i, ψ⟫_ℝ = 0) ∧ (∀ S, ∑ i ∈ S.1, ⟪X.value S i, ψ⟫_ℝ = σ) ∧
      Metric.infDist X.key (X.view U) ≤ σ ∧ ‖ψ‖ ^ 2 ≤ 1 := by
  obtain ⟨r, h1, h2, h3⟩ := exists_part (X.listed U X.miss) X.key
  have hr : X.key - r ∈ X.view U := Submodule.span_le.2 (by
    rintro _ ⟨p | S, rfl⟩
    · exact X.value_seen _ _ _ p.2.1 p.2.2
    · exact h S) h1
  refine ⟨‖r‖⁻¹ • r, ‖r‖, fun S i hi hU => ?_, fun S => ?_, ?_, ?_⟩
  · rw [real_inner_smul_right]
    exact mul_eq_zero_of_right _ (h2 (.inl ⟨(S, i), hi, hU⟩))
  · have : ⟪X.miss S, r⟫_ℝ = 0 := h2 (.inr S)
    rw [sum_value, real_inner_smul_right, real_inner_smul_right, this, h3, mul_zero, sub_zero]
    by_cases h0 : ‖r‖ = 0
    · simp [h0]
    · field_simp
  · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := X.key) hr
  · rw [norm_smul, norm_inv, norm_norm]
    exact pow_le_one₀ (by positivity) (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg r))

end Sharing
end LowerBounds.Looks
