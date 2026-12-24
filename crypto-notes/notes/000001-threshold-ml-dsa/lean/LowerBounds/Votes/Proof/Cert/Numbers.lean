import LowerBounds.Votes.Proof.Cert.Compose
/-! Tools for the numbers. -/

namespace LowerBounds.Votes.Cert
open Real

noncomputable section

theorem logs_eq {g m QV : ℕ} (hm : 0 < m) (hQV : 0 < QV) :
    logb 2 (8 * m) + logb 2 (exp 1 * QV / (g + 1)) = (1 + log (8 * m * QV / (g + 1))) / log 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hQ' : (0:ℝ) < QV := by exact_mod_cast hQV
  have hg : (0:ℝ) < g + 1 := by positivity
  unfold logb
  rw [← add_div]; congr 1
  have h1 : log (exp 1 * QV / (g + 1)) = 1 + log QV - log (g + 1) := by
    rw [log_div (by positivity) hg.ne', log_mul (exp_pos 1).ne' hQ'.ne', log_exp]
  have h2 : log (8 * m * QV / (g + 1)) = log (8 * m) + log QV - log (g + 1) := by
    rw [log_div (by positivity) hg.ne', log_mul (by positivity) hQ'.ne']
  rw [h1, h2]; ring

theorem bits_ge {lam g m QV n : ℕ} (B r : ℝ) (hm : 0 < m) (hQV : 0 < QV)
    (hc : (lam : ℝ) - 0.02 - (B + 3) / (g + 1) = n + r) (hr : 0 ≤ r)
    (hK : 2.7182818286 * (8 * m * QV / (g + 1)) ≤
      2 ^ n * (1 + r * 0.6931471803 + (r * 0.6931471803) ^ 2 / 2)) : B ≤ certBits lam g m QV := by
  have hg : (0:ℝ) < g + 1 := by positivity
  have hl2 := log_two_gt_d9
  have hl2' : (0:ℝ) < log 2 := by linarith
  have hKpos : (0:ℝ) < 8 * m * QV / (g + 1) := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    have : (0:ℝ) < QV := by exact_mod_cast hQV
    positivity
  set K : ℝ := 8 * m * QV / (g + 1)
  have hy : r * 0.6931471803 ≤ r * log 2 := mul_le_mul_of_nonneg_left hl2.le hr
  have hexp : 1 + r * 0.6931471803 + (r * 0.6931471803) ^ 2 / 2 ≤ exp (r * log 2) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
    have h0 : 0 ≤ r * 0.6931471803 := by positivity
    nlinarith
  have he := exp_one_lt_d9
  have hmain : exp 1 * K ≤ 2 ^ n * exp (r * log 2) := by
    have : exp 1 * K ≤ 2.7182818286 * K := by nlinarith
    refine this.trans (hK.trans ?_)
    gcongr
  have hlog : 1 + log K ≤ (n + r) * log 2 := by
    have := log_le_log (by positivity) hmain
    rw [log_mul (exp_pos 1).ne' hKpos.ne', log_exp, log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_pow] at this
    linarith
  unfold certBits
  rw [show (lam : ℝ) - logb 2 (8 * m) - logb 2 (exp 1 * QV / (g + 1)) - 0.02 =
      lam - 0.02 - (logb 2 (8 * m) + logb 2 (exp 1 * QV / (g + 1))) by ring, logs_eq hm hQV]
  have hL : (1 + log K) / log 2 ≤ n + r := by rw [div_le_iff₀ hl2']; linarith
  have : (B + 3) / (g + 1) ≤ lam - 0.02 - (1 + log K) / log 2 := by linarith
  rw [div_le_iff₀ hg] at this
  linarith

theorem bits_lt {lam g m QV n : ℕ} (B r : ℝ) (hm : 0 < m) (hQV : 0 < QV)
    (hc : (lam : ℝ) - 0.02 - (B + 3) / (g + 1) ≤ n + r) (hr : 0 ≤ r) (hr1 : r * 0.6931471808 < 1)
    (hK : 2 ^ n < 2.7182818283 * (8 * m * QV / (g + 1)) * (1 - r * 0.6931471808)) :
    certBits lam g m QV < B := by
  have hg : (0:ℝ) < g + 1 := by positivity
  have hl2 := log_two_lt_d9
  have hl2g := log_two_gt_d9
  have hl2' : (0:ℝ) < log 2 := by linarith
  have hKpos : (0:ℝ) < 8 * m * QV / (g + 1) := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    have : (0:ℝ) < QV := by exact_mod_cast hQV
    positivity
  set K : ℝ := 8 * m * QV / (g + 1)
  set y := r * log 2
  have hy : y ≤ r * 0.6931471808 := mul_le_mul_of_nonneg_left hl2.le hr
  have hy1 : y < 1 := lt_of_le_of_lt hy hr1
  have hy0 : 0 ≤ y := by positivity
  have hexp : exp y * (1 - y) ≤ 1 := by
    have h1 := add_one_le_exp (-y)
    have h2 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos y]
  have he := exp_one_gt_d9
  have hmain : 2 ^ n * exp y < exp 1 * K := by
    have h1 : (2:ℝ) ^ n * exp y * (1 - r * 0.6931471808) ≤ 2 ^ n := by
      have : exp y * (1 - r * 0.6931471808) ≤ exp y * (1 - y) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos y).le; linarith
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) n]
    have h2 : 2.7182818283 * K * (1 - r * 0.6931471808) ≤ exp 1 * K * (1 - r * 0.6931471808) := by
      have : 0 ≤ 1 - r * 0.6931471808 := by linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he.le hKpos.le) this
      linarith
    have h3 : 0 < 1 - r * 0.6931471808 := by linarith
    nlinarith
  have hlog : (n + r) * log 2 < 1 + log K := by
    have := log_lt_log (by positivity) hmain
    rw [log_mul (exp_pos 1).ne' hKpos.ne', log_exp, log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_pow] at this
    simp only [y] at this
    linarith
  unfold certBits
  rw [show (lam : ℝ) - logb 2 (8 * m) - logb 2 (exp 1 * QV / (g + 1)) - 0.02 =
      lam - 0.02 - (logb 2 (8 * m) + logb 2 (exp 1 * QV / (g + 1))) by ring, logs_eq hm hQV]
  have hL : (n : ℝ) + r < (1 + log K) / log 2 := by rw [lt_div_iff₀ hl2']; linarith
  have : lam - 0.02 - (1 + log K) / log 2 < (B + 3) / (g + 1) := by linarith
  rw [lt_div_iff₀ hg] at this
  linarith

end
end LowerBounds.Votes.Cert
