import MomentMatching.Proof.Poisson
/-! # Discrete Gaussians -/

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory
namespace MomentMatching.Proof.Discrete
section
variable {κ : Type} [Fintype κ]
noncomputable def Nd (σ x : κ → ℝ) : ℝ := (∏ i, (σ i * √(2 * Real.pi))⁻¹) * rho σ x

end
end MomentMatching.Proof.Discrete
end

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory
namespace MomentMatching.Proof.Discrete
set_option linter.unusedSectionVars false
section
variable {α : Type} [Inhabited α]

theorem wP_apply {f : α → ℝ≥0∞} (h0 : ∑' a, f a ≠ 0) (ht : ∑' a, f a ≠ ∞) (a : α) :
    wP f a = f a * (∑' a, f a)⁻¹ := by
  unfold wP; rw [dif_pos ⟨h0, ht⟩, PMF.normalize_apply]

theorem wP_smul {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    wP (fun a => c * f a) = wP f := by
  unfold wP
  by_cases h : ∑' a, f a ≠ 0 ∧ ∑' a, f a ≠ ∞
  · have h' : ∑' a, c * f a ≠ 0 ∧ ∑' a, c * f a ≠ ∞ := by
      rw [ENNReal.tsum_mul_left]; exact ⟨mul_ne_zero hc0 h.1, ENNReal.mul_ne_top hct h.2⟩
    rw [dif_pos h, dif_pos h']
    ext a
    rw [PMF.normalize_apply, PMF.normalize_apply, ENNReal.tsum_mul_left,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    calc c * f a * (c⁻¹ * (∑' a, f a)⁻¹) = (c * c⁻¹) * (f a * (∑' a, f a)⁻¹) := by ring
      _ = f a * (∑' a, f a)⁻¹ := by rw [ENNReal.mul_inv_cancel hc0 hct, one_mul]
  · have h' : ¬ (∑' a, c * f a ≠ 0 ∧ ∑' a, c * f a ≠ ∞) := by
      rw [ENNReal.tsum_mul_left]
      rintro ⟨h1, h2⟩
      apply h
      refine ⟨fun e => h1 (by rw [e, mul_zero]), fun e => h2 (by rw [e, ENNReal.mul_top hc0])⟩
    rw [dif_neg h, dif_neg h']

theorem tsum_ite_le (p : PMF α) (E : α → Prop) : ∑' a, (if E a then p a else 0) ≤ 1 := by
  rw [← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => by split_ifs <;> simp

theorem cond_apply (p : PMF α) (E : α → Prop) (h0 : ∑' a, (if E a then p a else 0) ≠ 0) (a : α) :
    cond p E a = (if E a then p a else 0) * (∑' a, if E a then p a else 0)⁻¹ :=
  wP_apply h0 (ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_ite_le p E)) a

theorem cond_wP {f : α → ℝ≥0∞} (h0 : ∑' a, f a ≠ 0) (ht : ∑' a, f a ≠ ∞) (E : α → Prop) :
    cond (wP f) E = wP fun a => if E a then f a else 0 := by
  unfold cond
  have : (fun a => if E a then wP f a else 0) = fun a => (∑' a, f a)⁻¹ * (if E a then f a else 0) := by
    funext a; rw [wP_apply h0 ht]; split_ifs <;> simp [mul_comm]
  rw [this, wP_smul (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)]

end
end MomentMatching.Proof.Discrete
end

section
open scoped ENNReal BigOperators Classical
open Real
namespace MomentMatching.Proof.Tilt
open Proof.Discrete
variable {κ : Type} [Fintype κ]
noncomputable def W (σ u : κ → ℝ) : ℝ≥0∞ := ∑' z : κ → ℤ, ENNReal.ofReal (rho σ fun i => (z i : ℝ) - u i)

theorem W_eq {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) (u : κ → ℝ) :
    W σ u = ∏ i, ENNReal.ofReal (Mass.theta (σ i ^ 2) (u i)) := by
  have hw : ∀ z : κ → ℤ, ENNReal.ofReal (rho σ fun i => (z i : ℝ) - u i) =
      ∏ i, ENNReal.ofReal (exp (-((z i : ℝ) - u i) ^ 2 / (2 * σ i ^ 2))) := by
    intro z
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le), ← exp_sum]
    unfold rho nsq; congr 2
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hσ i).ne'
    field_simp
  unfold W
  simp_rw [hw]
  rw [Means.tsum_pi_prod κ fun i (n : ℤ) => ENNReal.ofReal (exp (-((n : ℝ) - u i) ^ 2 / (2 * σ i ^ 2)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (exp_pos _).le)
    (Mass.summable_theta (by have := hσ i; positivity) (u i))]
  rfl

theorem W_pos {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) (u : κ → ℝ) : W σ u ≠ 0 := by
  rw [W_eq hσ]
  exact Finset.prod_ne_zero_iff.2 fun i _ =>
    (ENNReal.ofReal_pos.2 (Mass.theta_pos (by have := hσ i; positivity) _)).ne'

theorem W_ne_top {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) (u : κ → ℝ) : W σ u ≠ ⊤ := by
  rw [W_eq hσ]
  exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top

end MomentMatching.Proof.Tilt
end
