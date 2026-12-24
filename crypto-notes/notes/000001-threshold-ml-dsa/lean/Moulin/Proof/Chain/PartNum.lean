import Common.Hops.Proof.Eval
import Common.Hops.Statement.ShortStream
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Statement.Field
open Common.ExpandA
noncomputable section
namespace Moulin.Proof.Part
open Common Finset Real
open Common.Gains (quantum)
set_option exponentiation.threshold 6000
variable {n d h : ℕ} (hn : n + d + h ≤ 2 ^ 258)
include hn
theorem hidden_le {k : ℕ} (hk : k ≤ 2 ^ 200) {x : ℝ} (hx : 0 ≤ x) : plusShort (quantum n d h) k x ≤ 1.000001 * x + 1 / 2 ^ 800 := by
  have hn : (n : ℝ) + d + h ≤ 2 ^ 258 := by exact_mod_cast hn
  have hk : (k : ℝ) ≤ 2 ^ 200 := by exact_mod_cast hk
  have n0 : (0 : ℝ) ≤ n := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have h0 : (0 : ℝ) ≤ h := by positivity
  simp only [plusShort, quantum, Nat.cast_one, one_mul]
  have e : ((k : ℝ) + h) * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 884 :=
    (mul_le_mul_of_nonneg_right (show (k : ℝ) + h ≤ 2 ^ 259 by linarith) (by positivity)).trans (by norm_num)
  have f : (d : ℝ) * n * (1 / 2 ^ 1400) ≤ 1 / 2 ^ 884 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (show (d : ℝ) ≤ 2 ^ 258 by linarith) (show (n : ℝ) ≤ 2 ^ 258 by linarith) n0
      (by positivity)) (by positivity)).trans (by norm_num)
  have a := sq_sqrt (show 0 ≤ x + ((k : ℝ) + h) * (1 / 2 ^ 1400) by positivity)
  have b := sq_sqrt (show 0 ≤ (d : ℝ) * n * (1 / 2 ^ 1400) by positivity)
  have t : (1 + 1 / 2 ^ 20) * (1 / 2 ^ 884) + 4 * (1 + 2 ^ 20) * (1 / 2 ^ 884) ≤ (1 / 2 ^ 800 : ℝ) := by norm_num
  generalize ((k : ℝ) + h) * (1 / 2 ^ 1400) = E at *
  generalize (d : ℝ) * n * (1 / 2 ^ 1400) = F at *
  generalize (1 / 2 ^ 884 : ℝ) = u at *
  generalize (1 / 2 ^ 800 : ℝ) = u' at *
  nlinarith [sq_nonneg (√(x + E) / 2 ^ 10 - 2 ^ 11 * √F)]
omit hn
theorem share_le : (1 : ℝ) / q ^ 1280 ≤ 1 / 2 ^ 1280 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _)
end Moulin.Proof.Part
