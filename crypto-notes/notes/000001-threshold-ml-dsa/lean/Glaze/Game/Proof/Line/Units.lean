import Glaze.Game.Proof.Line.Plan
/-! # Units at 640 places -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped ENNReal

/-- A number of units, at 640 places. -/
theorem units_near (u : ℤ) : |(u * fix 700 unit / 2 ^ 60 : ℤ) / 2 ^ 640 - u * unit| ≤ 2⁻¹ ^ 500 * (1 + |u * unit|) := by
  have f := fix_near 700 unit
  have un := Qty.unit_mem.1
  generalize fix 700 unit = F at *
  have q1 : ((u * F / 2 ^ 60 : ℤ) : ℝ) * 2 ^ 60 ≤ u * F := by
    have := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (u * F) (b := 2 ^ (60 : ℕ)) (by norm_num))
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using this
  have q2 : (u * F : ℝ) < ((u * F / 2 ^ 60 : ℤ) + 1) * 2 ^ 60 := by
    have := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (u * F) (b := 2 ^ (60 : ℕ)) (by norm_num))
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_one] using this
  generalize ((u * F / 2 ^ 60 : ℤ) : ℝ) = q at *
  have tu := mul_le_mul_of_nonneg_left un (abs_nonneg (u : ℝ))
  have e : |u * (F / 2 ^ 700 - unit)| ≤ |(u : ℝ)| * 2⁻¹ ^ 700 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left f (abs_nonneg _)
  rw [abs_mul (u : ℝ) unit, abs_of_pos (show 0 < unit by linarith)]
  have a := abs_nonneg (u : ℝ)
  generalize |(u : ℝ)| = W at *
  rw [abs_le] at e ⊢
  constructor <;> linarith [e.1, e.2]
theorem side_eq (ρ : Row) (h : ℕ) (j : Fin 3) : (proposal ρ h j).σ = side j := by fin_cases j <;> rfl
theorem lift_eq (ρ : Row) (h : ℕ) (j : Fin 3) : (proposal ρ h j).t = lift ρ j := by
  fin_cases j
  exacts [rfl, rfl, Nat.cast_zero.symm]

end Glaze.Game.Line
