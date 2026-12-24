import LargeTables.Statement.Numbers
import MoulinTables.Proof.Verdict.Last

/-! # The two integers, and the margin -/
noncomputable section
namespace LargeTables.Signer
open Common Finset MoulinTables
open MoulinCores (bits nearest)
open MoulinCores.Threshold (bits_nat bits_pos)

namespace Ends
theorem step_eq : Row.three.step₁ = 516 * 8380417 / 2 ^ 17 := by simp only [Row.step₁, Row.k₁, Row.k₂, Row.n, q]; norm_num
theorem circle_eq : Row.three.circle = 2 ^ 17 / (8 / 3 * (516 * 8380417 / 2 ^ 17)) := by
  simp only [Row.circle, Row.v₁, Row.v₂, step_eq, Row.n]
theorem circle_le : Row.three.circle ≤ 1.49 := by rw [circle_eq]; norm_num
theorem bits30 : bits 30 = 1 / 2 ^ 30 := by exact_mod_cast bits_nat 30
theorem bits43 : bits 43 = 1 / 2 ^ 43 := by exact_mod_cast bits_nat 43
theorem level_div : Row.three.level / Row.three.circle = 28668.2 * √(8 / 3) / 2 ^ 17 := by
  have r : √(8 / 3 : ℝ) * √(8 / 3) = 8 / 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √(8 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have e : Row.three.level = 9.13 * (3140 / (√(8 / 3) * (516 * 8380417 / 2 ^ 17))) := by simp only [Row.level, Row.v₁, Row.v₂, step_eq]
  rw [e, circle_eq]
  generalize √(8 / 3 : ℝ) = t at r r0
  field_simp
  nlinarith
theorem gain_eq : gain = 2132919163 := by
  rw [gain, nearest, Nat.floor_eq_iff (by positivity)]
  simp only [Row.k₁, Row.k₂, q]
  norm_num
theorem lead_eq : lead = 6588621948905050795 := by
  have lo : (1.6329931618554520654648 : ℝ) ≤ √(8 / 3) := Real.le_sqrt_of_sq_le (by norm_num)
  have hi : √(8 / 3 : ℝ) ≤ 1.6329931618554520654649 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [lead, mul_div_assoc, add_div, level_div, bits30, circle_eq, Nat.ceil_eq_iff (by norm_num)]
  generalize √(8 / 3 : ℝ) = t at lo hi
  constructor <;> norm_num at lo hi ⊢ <;> linarith
/-- The margin is at least 2^-30. -/
theorem margin_ge : 1 / 2 ^ 30 ≤ margin := by
  have L0 := Row.three.circle_pos
  have c := Nat.le_ceil (2 ^ 64 * (Row.three.level + bits 30) / Row.three.circle)
  rw [div_le_iff₀ L0, bits30] at c
  rw [margin, lead, bits30, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith
theorem margin_le : margin ≤ 1 / 2 ^ 29 := by
  have L0 := Row.three.circle_pos
  have l0 : 0 ≤ Row.three.level / Row.three.circle := by rw [level_div]; positivity
  have x0 : 0 ≤ 2 ^ 64 * (Row.three.level + bits 30) / Row.three.circle := by
    rw [mul_div_assoc, add_div, bits30]; positivity
  have c := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one x0).le L0.le
  rw [mul_add Row.three.circle, mul_div_cancel₀ _ L0.ne', bits30] at c
  rw [margin, lead, bits30, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have := circle_le
  linarith
theorem widest_le : widest ≤ 0.01165 := by
  have := circle_le; have := margin_le
  rw [widest]; norm_num at *; linarith
end Ends

theorem constants : Constants := ⟨Ends.gain_eq, Ends.lead_eq⟩

end LargeTables.Signer
