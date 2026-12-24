import Gyre.Circuit.Proof.Slot
/-! # The facts on numbers that the comments of the statement use -/
namespace Gyre.Circuit.Witness
open Common

/-- The form of `q`, the room for the nonce and for the rounding, the divisor of a trit, the exponent of a cube root, and
the lengths of the tapes. -/
theorem numbers : q = 2 ^ 23 - 2 ^ 13 + 1 ∧ 16 * 523776 = q - 1 ∧ (1898495 : Fq) ^ 2 = -3 ∧
    3 * 1862315 = 1 + 2 * ((q - 1) / 3) ∧ 80453 + 5635 + 5635 + 2830 + 5660 + 24 * 1536 = 137077 ∧
    23 * 2830 + 6 * 1280 + 1536 + 4 * 1536 = 80450 ∧ 264 + 5640 + 5640 = 11544 := by decide +kernel
/-- 10 is a non-residue. -/
theorem ten : ¬ IsSquare (10 : Fq) := by
  have : legendreSym q 10 = -1 := by norm_num
  exact_mod_cast (legendreSym.eq_neg_one_iff q).1 this
end Gyre.Circuit.Witness
