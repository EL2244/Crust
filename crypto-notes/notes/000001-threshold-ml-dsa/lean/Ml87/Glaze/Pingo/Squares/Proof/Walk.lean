import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
-- A copy of `Pingo.Squares.Proof.Walk`, cut to what is used here, with no constant changed.
/-! # Bounds on the integer square root -/
namespace Pingo.Squares
open Finset Function

theorem isqrt_nonneg (x : ℤ) : 0 ≤ isqrt x := Int.sqrt_nonneg x

theorem isqrt_natCast (n : ℕ) : isqrt n = Nat.sqrt n := by simp [isqrt, Int.sqrt]

theorem isqrt_sq_le {x : ℤ} (h : 0 ≤ x) : isqrt x ^ 2 ≤ x := by
  lift x to ℕ using h
  rw [isqrt_natCast]; exact_mod_cast Nat.sqrt_le' x

theorem lt_isqrt_succ_sq {x : ℤ} (h : 0 ≤ x) : x < (isqrt x + 1) ^ 2 := by
  lift x to ℕ using h
  rw [isqrt_natCast]; exact_mod_cast Nat.lt_succ_sqrt' x

end Pingo.Squares
