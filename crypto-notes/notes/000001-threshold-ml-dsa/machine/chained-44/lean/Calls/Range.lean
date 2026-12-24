import Calls.Num
/-! Rounding by multiplication equals rounding by division. Core Lean only. -/
namespace Threshold.Num

theorem rdMul14_eq (w : Nat) (h : w < 8380417) : rdMul14 w = (90112 * w + 8380417) / (2 * 8380417) % 45056 := by
  have : (w * 756653072912 + 2 ^ 46) / 2 ^ 47 = (90112 * w + 8380417) / (2 * 8380417) := by
    generalize hr : (90112 * w + 8380417) / (2 * 8380417) = r
    have a : 2 * 8380417 * r + 1 ≤ 90112 * w + 8380417 ∧ 90112 * w + 8380417 + 1 ≤ 2 * 8380417 * (r + 1) := by omega
    clear hr
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [rdMul14, this]
end Threshold.Num
