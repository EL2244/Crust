import Ml87.Glaze.Steps.Statement.Chain
-- A copy of `Glaze.Proof.Figures`, cut to what is used here, with no constant changed.
/-! # Glaze: the figures read off the bound -/
set_option exponentiation.threshold 512
noncomputable section
/-- `2^{-x}`. -/
def Glaze.Terms.bits (x : ℝ) : ℝ := (2 : ℝ) ^ (-x)

namespace Glaze.Proof
open Real Glaze Glaze.Terms

theorem bits_pos (x : ℝ) : 0 < bits x := rpow_pos_of_pos two_pos _

theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by
  rw [bits, rpow_neg zero_le_two, rpow_natCast, one_div]

theorem bits_lit (n : ℕ) [n.AtLeastTwo] : bits (OfNat.ofNat n) = 1 / 2 ^ (OfNat.ofNat n : ℕ) := bits_nat n

theorem bits_pow (x : ℝ) (k : ℕ) : bits x ^ k = bits (x * k) := by
  rw [bits, bits, ← rpow_natCast, ← rpow_mul zero_le_two, neg_mul]

theorem bits_eq_exp (x : ℝ) : bits x = exp (-x * log 2) := by
  rw [bits, rpow_def_of_pos two_pos, mul_comm]

/-- A factor `e^L` and the power `1 - a` cost at most `b` bits at an advantage of at least `2⁻¹⁹²`. -/
theorem power_loss {x a L b : ℝ} (hx : bits 192 ≤ x) (ha : 0 ≤ a) (h : L + 192 * a * log 2 ≤ b * log 2) :
    exp L * x ^ (1 - a) ≤ (2 : ℝ) ^ b * x := by
  have x0 : 0 < x := (bits_pos _).trans_le hx
  have hl : -192 * log 2 ≤ log x := by
    rw [le_log_iff_exp_le x0, ← bits_eq_exp]; exact hx
  rw [rpow_sub x0, rpow_one, rpow_def_of_pos x0, rpow_def_of_pos two_pos, div_eq_mul_inv, ← exp_neg, mul_comm x,
    ← mul_assoc, ← exp_add]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right hl ha]

end Glaze.Proof
