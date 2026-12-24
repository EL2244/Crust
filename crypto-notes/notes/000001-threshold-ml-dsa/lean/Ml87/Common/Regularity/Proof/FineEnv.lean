import Ml87.Common.Regularity.Proof.Plan
import Ml87.Common.Regularity.Proof.NumSpan
-- A copy of `Common.Regularity.Proof.FineEnv` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A lower bound on the sine of the angle of a small frequency -/

noncomputable section
namespace Common.Regularity
open Classical Finset Real _root_.Common.Regularity.Num
namespace Fine

theorem sin_ang_mid {n : ℕ} (hn : n ≤ 16384) : 3.1415 * n / 8380417 ≤ sin (ang n) := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have n1 : (n : ℝ) ≤ 16384 := by exact_mod_cast hn
  have lo : 3.141592 * n / 8380417 ≤ ang n := by unfold ang; gcongr; exact pi_gt_d6.le
  have hi : ang n ≤ 0.01 := by
    refine le_trans (show ang n ≤ 4 * 16384 / 8380417 by unfold ang; gcongr; exact pi_le_four) (by norm_num)
  have a0 := ang_nonneg n
  have cube : ang n ^ 3 ≤ 0.0001 * ang n := by nlinarith [mul_le_mul hi hi a0 (by norm_num)]
  have := sin_ge_sub_cube a0
  linarith

end Fine
open Fine

end Common.Regularity
