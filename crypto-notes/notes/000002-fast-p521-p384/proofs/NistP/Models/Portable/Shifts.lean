import NistP.Models.Portable.Digits
import Mathlib.Tactic.Ring

/-! # The digits as the method reads them: from a number of `B` bits that is shifted left each turn -/
namespace NistP.Models.Portable

theorem testBit_shifted {x j p B : ℕ} (h1 : j ≤ p) (h2 : p < B) :
    (x <<< j % 2 ^ B).testBit p = x.testBit (p - j) := by
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h1, h2]

/-- After `j` shifts by one, the bit at the place of the top column is the sign of column `cols - 1 - j`. -/
theorem column_bit {x cols a j B : ℕ} (hj : j < cols) (h : a + cols ≤ B) :
    (x <<< j % 2 ^ B).testBit (a + (cols - 1)) = x.testBit (a + (cols - 1 - j)) := by
  rw [testBit_shifted (by omega) (by omega)]; congr 1; omega

/-- After a shift by `pad` and `j` shifts by six, the top six of `pad + 6 (m + 1)` bits are digit `m - j`. -/
theorem top_bits {h pad m j : ℕ} (hj : j ≤ m) :
    (h <<< (pad + 6 * j) % 2 ^ (pad + 6 * (m + 1))) >>> (pad + 6 * m) = bits h (m - j) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bits, show 64 ^ (m - j) = 2 ^ (6 * (m - j)) from (Nat.pow_mul 2 6 _).symm, show 64 = 2 ^ 6 from rfl, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
  by_cases hi : i < 6
  · rw [show pad + 6 * m + i - (pad + 6 * j) = i + 6 * (m - j) by omega]
    simp [hi, show pad + 6 * m + i < pad + 6 * (m + 1) by omega, show pad + 6 * j ≤ pad + 6 * m + i by omega]
  · simp [hi, show ¬ pad + 6 * m + i < pad + 6 * (m + 1) by omega]

/-- The place by a complement under the sign. -/
theorem place_eq : ∀ w < 64, place w = (w ^^^ if w.testBit 5 then 0 else 63) % 32 ∧ decide (w < 32) = !w.testBit 5 := by
  decide

end NistP.Models.Portable
