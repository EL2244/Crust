import MirroredPick.Proof.Tests
import MirroredPick.Proof.Forms
/-! # The tests of a step: witnesses and controls -/
noncomputable section
namespace MirroredPick.Witness
open Classical Common
open scoped ENNReal

theorem mass_ones (ρ : ℕ) (hρ : ρ < 2 ^ 13) (σ : ℤˣ) :
    tests 13 0 ρ σ [1, 1] = if Above 13 0 ρ σ then 2 * (P : ℝ≥0∞)⁻¹ ^ 2 else 0 := by
  have g : (groups 13).length = 2 := rfl
  have s : Says 13 0 [1, 1] (σ * σ) := by
    rw [Says, Int.units_mul_self, if_neg (by decide), g, List.countP_eq_zero.2 (by simp)]
    decide
  rw [(tests_of forms_hold place 13 (by norm_num) (by norm_num) 0 (by norm_num) ρ hρ σ σ).2.2 [1, 1] (by simp), g]
  simp only [s, true_iff, List.length_cons, List.length_nil, true_and]

theorem above_low : Above 13 0 0 1 := by unfold Above TopZero; decide
theorem above_high : Above 13 0 (2 ^ 12) (-1) := by unfold Above TopZero; decide
theorem not_above_high : ¬ Above 13 0 (2 ^ 12) 1 := by unfold Above TopZero; decide

theorem tests_differ : tests 13 0 0 1 ≠ tests 13 0 (2 ^ 12) 1 := fun h => by
  have e := mass_ones 0 (by norm_num) 1
  rw [h, mass_ones _ (by norm_num), if_neg not_above_high, if_pos above_low] at e
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))) e.symm

/-- At `n = 13`, two masks under opposite signs have the same verdict and show the same tests, and two masks with opposite
verdicts show different ones. -/
theorem tests_met : (Above 13 0 0 1 ↔ Above 13 0 (2 ^ 12) (-1)) ∧ tests 13 0 0 1 = tests 13 0 (2 ^ 12) (-1) ∧
    ¬ (Above 13 0 0 1 ↔ Above 13 0 (2 ^ 12) 1) ∧ tests 13 0 0 1 ≠ tests 13 0 (2 ^ 12) 1 :=
  have h : Above 13 0 0 1 ↔ Above 13 0 (2 ^ 12) (-1) := iff_of_true above_low above_high
  ⟨h, tests_same (tests_of forms_hold place) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) h, fun e => not_above_high (e.1 above_low), tests_differ⟩

/-- Control: let the top bit not turn with the sign of the nonce, as if `σ'` were always 1 in a front. Then two choices of mask and sign with the
same verdict show different tests. -/
theorem sign_needed : ∃ (ρ ρ₂ : ℕ) (σ σ₂ : ℤˣ), ρ < 2 ^ 13 ∧ ρ₂ < 2 ^ 13 ∧ (Above 13 0 ρ σ ↔ Above 13 0 ρ₂ σ₂) ∧
    tests 13 0 ρ 1 ≠ tests 13 0 ρ₂ 1 :=
  ⟨0, 2 ^ 12, 1, -1, by norm_num, by norm_num, tests_met.1, tests_differ⟩

end MirroredPick.Witness
