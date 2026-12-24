import Ogive.Proof.Rows.ClosedBase
/-! # The mass of one count in closed form -/
noncomputable section
namespace Ogive.Ints
open Classical Common Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open One

namespace One
theorem integrable_piece (lo hi a b B : ℝ) :
    Integrable ((Set.Ico lo hi).indicator fun x => a * exp (-B * x) + b) (gaussianReal 0 1) :=
  (((integrable_exp_mul_gaussianReal (-B)).const_mul a).add (integrable_const b)).indicator measurableSet_Ico
/-- The normal mean of an exponential over a cell is a cell of the shifted normal. -/
theorem piece {lo hi : ℝ} (h : lo ≤ hi) (a b B : ℝ) :
    ∫ x, (Set.Ico lo hi).indicator (fun x => a * exp (-B * x) + b) x ∂gaussianReal 0 1 =
      a * exp (B ^ 2 / 2) * cell (lo + B) (hi + B) + b * cell lo hi := by
  let φ (x : ℝ) : ℝ := exp (-x ^ 2 / 2) / √(2 * π)
  have c : Continuous φ := by fun_prop
  have e (x : ℝ) : gaussianPDFReal 0 1 x • (Set.Ico lo hi).indicator (fun x => a * exp (-B * x) + b) x =
      (Set.Ico lo hi).indicator (fun x => a * exp (B ^ 2 / 2) * φ (x + B) + b * φ x) x := by
    by_cases m : x ∈ Set.Ico lo hi
    · have s : exp (B ^ 2 / 2) * exp (-(x + B) ^ 2 / 2) = exp (-x ^ 2 / 2) * exp (-B * x) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      simp only [Set.indicator_of_mem m, gaussianPDFReal, φ, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
      linear_combination -(a / √(2 * π)) * s
    · simp only [Set.indicator_of_notMem m, smul_zero]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [e]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
  rfl
variable (ρ : Row)
theorem floor_score (h : 0 < ρ.bnd) (k : ℤ) (x : ℝ) : ⌊score ρ x⌋ = k ↔ x ∈ Set.Ico (edge ρ k) (edge ρ (k + 1)) := by
  rw [Int.floor_eq_iff, Set.mem_Ico, ← le_score ρ h, ← not_le (a := edge ρ (k + 1)), ← le_score ρ h, not_le, Int.cast_add, Int.cast_one]
theorem edge_le (h : 0 < ρ.bnd) (k : ℤ) : edge ρ k ≤ edge ρ (k + 1) := by
  have := u_pos ρ
  exact div_le_div_of_nonneg_right (by push_cast; linarith) (B_pos ρ h).le
/-- The factor of the exponential in the chance to stay in the cell k. -/
def lead (k : ℤ) : ℝ := exp (k * ρ.u₁ - (ρ.Λ / 3 + ρ.B ^ 2 / 2)) / (1 - ρ.ϱ)
theorem keep_score (x : ℝ) : keep ρ (score ρ x) = lead ρ ⌊score ρ x⌋ * exp (-ρ.B * x) + -ρ.ϱ / (1 - ρ.ϱ) := by
  have u := u_pos ρ
  have r : exp ρ.u₁ - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 u)).ne'
  have r' : 1 - ρ.ϱ ≠ 0 := (sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos u))).ne'
  have a : ρ.ϱ * exp ρ.u₁ = 1 := by rw [Row.ϱ, ← exp_add, neg_add_cancel, exp_zero]
  have h4 : score ρ x * ρ.u₁ = ρ.Λ / 3 + ρ.B ^ 2 / 2 + ρ.B * x := div_mul_cancel₀ _ u.ne'
  have e : exp (ρ.u₁ * (1 - Int.fract (score ρ x))) =
      exp ρ.u₁ * exp (⌊score ρ x⌋ * ρ.u₁ - (ρ.Λ / 3 + ρ.B ^ 2 / 2)) * exp (-ρ.B * x) := by
    rw [← exp_add, ← exp_add, Int.fract]; congr 1; linear_combination -h4
  rw [keep, lead, e]
  generalize exp (⌊score ρ x⌋ * ρ.u₁ - (ρ.Λ / 3 + ρ.B ^ 2 / 2)) = A
  generalize exp (-ρ.B * x) = X
  field_simp
  linear_combination (1 - A * X) * a
theorem stay_eq (k : ℤ) : stay ρ k = lead ρ k * exp (ρ.B ^ 2 / 2) * cell (edge ρ k + ρ.B) (edge ρ (k + 1) + ρ.B) +
    -ρ.ϱ / (1 - ρ.ϱ) * cell (edge ρ k) (edge ρ (k + 1)) := by
  have e : exp (k * ρ.u₁ - ρ.Λ / 3) = exp (k * ρ.u₁ - (ρ.Λ / 3 + ρ.B ^ 2 / 2)) * exp (ρ.B ^ 2 / 2) := by
    rw [← exp_add]; congr 1; ring
  rw [stay, lead, e]; ring
end One

theorem closed : Closed := by
  intro ρ hb k
  let f (x : ℝ) : ℝ := (Set.Ico (edge ρ k) (edge ρ (k + 1))).indicator (fun x => lead ρ k * exp (-ρ.B * x) + -ρ.ϱ / (1 - ρ.ϱ)) x +
    (Set.Ico (edge ρ (k - 1)) (edge ρ (k - 1 + 1))).indicator (fun x => -lead ρ (k - 1) * exp (-ρ.B * x) + (1 - -ρ.ϱ / (1 - ρ.ϱ))) x
  have hf (x : ℝ) : f x = (if ⌊score ρ x⌋ = k then keep ρ (score ρ x) else 0) +
      if ⌊score ρ x⌋ + 1 = k then 1 - keep ρ (score ρ x) else 0 := by
    simp only [f, Set.indicator_apply, ← floor_score ρ hb, keep_score, eq_sub_iff_add_eq]
    congr 1 <;> split_ifs with h
    · rw [h]
    · rfl
    · rw [← h, add_sub_cancel_right]; ring
    · rfl
  have f0 (x : ℝ) : 0 ≤ f x := by
    obtain ⟨k0, k1⟩ := keep_mem ρ (score ρ x)
    rw [hf]; refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith
  have fi : Integrable f (gaussianReal 0 1) := (integrable_piece ..).add (integrable_piece ..)
  have e : ρ.normalCount 1 k = .ofReal (∫ x, f x ∂gaussianReal 0 1) := by
    have := sum_eq ρ fun n => if n = k then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq] at this
    rw [this, ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ f0)]
    refine lintegral_congr fun x => ?_
    obtain ⟨k0, k1⟩ := keep_mem ρ (score ρ x)
    rw [over_dither ρ fun n => if n = k then 1 else 0, hf]
    split_ifs with h h'
    · omega
    all_goals simp
  rw [mass, e, ENNReal.toReal_ofReal (integral_nonneg f0), integral_add (integrable_piece ..) (integrable_piece ..),
    piece (edge_le ρ hb _), piece (edge_le ρ hb _), stay_eq, stay_eq, sub_add_cancel]
  ring
end Ogive.Ints
