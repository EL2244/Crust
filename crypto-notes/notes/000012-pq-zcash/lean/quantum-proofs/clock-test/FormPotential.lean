import Mathlib
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace ClockFunnel
section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- quadratic form of an operator -/
noncomputable def qf (Z : E →ₗ[ℂ] E) (w : E) : ℝ := (⟪w, Z w⟫_ℂ).re

/-- the potential <u>_Z, by the sup formula. -/
noncomputable def pot (Z : E →ₗ[ℂ] E) (u : E) : EReal :=
  ⨆ w : E, ((2 * (⟪w, u⟫_ℂ).re - qf Z w : ℝ) : EReal)

def PotLe (Z : E →ₗ[ℂ] E) (u : E) (C : ℝ) : Prop := ∀ w : E, 2 * (⟪w, u⟫_ℂ).re - qf Z w ≤ C

theorem pot_le_iff (Z : E →ₗ[ℂ] E) (u : E) (C : ℝ) : pot Z u ≤ (C : EReal) ↔ PotLe Z u C := by
  simp only [pot, PotLe, iSup_le_iff, EReal.coe_le_coe_iff]

/-- Pullback of the potential in general form: K : F → E any linear map with adjoint K'. No positivity, no projector. -/
theorem pot_pullback (Z : E →ₗ[ℂ] E) (K : F →ₗ[ℂ] E) (K' : E →ₗ[ℂ] F)
    (hK : ∀ w a, ⟪w, K' a⟫_ℂ = ⟪K w, a⟫_ℂ) (u : E) :
    pot (K' ∘ₗ Z ∘ₗ K) (K' u) ≤ pot Z u := by
  refine iSup_le fun w => ?_
  refine le_iSup_of_le (K w) (le_of_eq ?_)
  simp [qf, hK]

theorem qf_sub (Z : E →ₗ[ℂ] E) (hZ : Z.IsSymmetric) (w x : E) :
    qf Z (w - x) = qf Z w - 2 * (⟪w, Z x⟫_ℂ).re + qf Z x := by
  have h : (⟪x, Z w⟫_ℂ).re = (⟪w, Z x⟫_ℂ).re := by
    rw [← hZ x w, ← inner_conj_symm (Z x) w, Complex.conj_re]
  simp only [qf, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, h]; ring

theorem qf_smul (Z : E →ₗ[ℂ] E) (c : ℂ) (w : E) : qf Z (c • w) = ‖c‖ ^ 2 * qf Z w := by
  simp only [qf, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

/-- On the range the potential is <u|Z^+|u> = <x|Z|x>, u = Z x, Z ≥ 0. -/
theorem pot_range (Z : E →ₗ[ℂ] E) (hZ : Z.IsSymmetric) (hp : ∀ w, 0 ≤ qf Z w) (x : E) :
    pot Z (Z x) = (qf Z x : EReal) := by
  apply le_antisymm
  · rw [pot_le_iff]; intro w
    have := hp (w - x); rw [qf_sub Z hZ] at this; linarith
  · refine le_iSup_of_le x (le_of_eq ?_)
    congr 1; simp only [qf]; ring

/-- Off the range the potential is infinite (finite dimension). -/
theorem pot_top [FiniteDimensional ℂ E] (Z : E →ₗ[ℂ] E) (hZ : Z.IsSymmetric) (u : E)
    (hu : u ∉ LinearMap.range Z) : pot Z u = ⊤ := by
  have h1 : ∃ k, Z k = 0 ∧ ⟪k, u⟫_ℂ ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hu
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range Z), hZ.orthogonal_range]
    intro k hk; exact hc k hk
  obtain ⟨k, hk, hku⟩ := h1
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((conj (((y+1)/2 : ℝ) / ⟪k, u⟫_ℂ : ℂ)) • k))
  rw [EReal.coe_lt_coe_iff]
  have : qf Z k = 0 := by simp [qf, hk]
  rw [qf_smul, this, inner_smul_left, Complex.conj_conj, div_mul_cancel₀ _ hku, Complex.ofReal_re]
  linarith

end
end ClockFunnel
#print axioms ClockFunnel.pot_pullback
#print axioms ClockFunnel.pot_range
#print axioms ClockFunnel.pot_top
