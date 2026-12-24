import LargeFew.Statement.Guesses
import MoulinCores.Proof.Join.Figures

/-! # The figures for guesses at keys and for the smoothing factor -/
noncomputable section
namespace LargeFew.Guess
open Real MoulinCores MoulinCores.Join

theorem le_bits {x r : ℝ} (a : ℕ) (hx : x * (10 : ℕ) = a) (h : r ^ 10 ≤ 1 / 2 ^ a) : r ≤ bits x :=
  le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (bits_pos x).le (h.trans_eq (by
    rw [← bits_nat, bits, bits, ← rpow_natCast, ← rpow_mul two_pos.le, neg_mul, hx]))
set_option exponentiation.threshold 4000 in
theorem figures : Figures := by
  refine ⟨le_bits 1276 (by norm_num) (by norm_num), le_bits 1291 (by norm_num) (by norm_num), le_bits 1239 (by norm_num) (by norm_num),
    ⟨by rw [bits_ofNat]; norm_num, le_bits 639 (by norm_num) (by norm_num)⟩, ?_⟩
  have h : smoothFactor ≤ exp (1.01 / 2 ^ 109) := le_trans (by rw [smoothFactor, bits_ofNat]; norm_num) (add_one_le_exp _)
  calc smoothFactor ^ ((200 + 2) * 2 ^ 65) ≤ exp (1.01 / 2 ^ 109) ^ ((200 + 2) * 2 ^ 65) := pow_le_pow_left₀ (zero_le_one.trans one_le_smoothFactor) h _
    _ = exp (202 * 1.01 / 2 ^ 44) := by rw [← exp_nat_mul]; congr 1; norm_num
    _ ≤ 1 / (1 - 202 * 1.01 / 2 ^ 44) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ < _ := by rw [bits_ofNat]; norm_num

end LargeFew.Guess
