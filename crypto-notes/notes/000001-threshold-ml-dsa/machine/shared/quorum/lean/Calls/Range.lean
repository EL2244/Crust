import Calls.Num
/-! Rounding by multiplication equals rounding by division. Core Lean only. -/
namespace Threshold.Num

theorem rdMul14_eq (w : Nat) (h : w < 8380417) : rdMul14 w = (2 ^ 15 * w + 8380417) / (2 * 8380417) % 16384 := by
  have : (w * 275146571968 + 2 ^ 46) / 2 ^ 47 = (2 ^ 15 * w + 8380417) / (2 * 8380417) := by
    generalize hr : (2 ^ 15 * w + 8380417) / (2 * 8380417) = r
    have a : 2 * 8380417 * r + 1 ≤ 2 ^ 15 * w + 8380417 ∧ 2 ^ 15 * w + 8380417 + 1 ≤ 2 * 8380417 * (r + 1) := by omega
    clear hr
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [rdMul14, this]
end Threshold.Num
