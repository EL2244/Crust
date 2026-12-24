import LowerBounds.Timelock.Proof.Far.Upper
/-! One row of numbers, with both sides. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped ENNReal

theorem quarter_lead (T j : ℕ) : binLead 2 (1 / 4) T j = min (T + ⌊(1 / 4 : ℝ) * T⌋) (9 * 2 ^ j - 6) := by
  have : ((2 : ℝ) ^ (j + 1) - 1) / (1 / 4) = ((8 * 2 ^ j - 4 : ℤ) : ℝ) := by push_cast; ring
  rw [binLead, this, Int.ceil_intCast]; congr 1; ring

theorem row_cap : ⌊(1 / 4 : ℝ) * (2 ^ 27 : ℕ)⌋ = 2 ^ 25 := by
  rw [Int.floor_eq_iff]; norm_num

theorem row_upper : upper (1 / 4) (2 ^ 27) 864000 25 ≤ 34.41 := by
  simp only [upper, fl, fc, quarter_lead, row_cap, sum_range_succ, sum_range_zero]
  norm_num [Int.toNat]

theorem logb_ge {r : ℝ} {a b : ℕ} (hb : 0 < b) (h : (2 : ℝ) ^ a ≤ r ^ b) : (a : ℝ) / b ≤ logb 2 r := by
  have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at this
  rw [div_le_iff₀ (by exact_mod_cast hb)]; linarith

theorem row_cond (H : ℕ) (h : H ≤ 2 ^ 26) : len (1 / 4) H ≤ len (1 / 4) (2 ^ 27) * log 2 := by
  have a := log_two_gt_d9
  have b : (H : ℝ) ≤ 2 ^ 26 := by exact_mod_cast h
  simp only [len]; push_cast; nlinarith

theorem row_average : ENNReal.ofReal 28.7 ≤ liminf ((binSched 2 (1 / 4) (2 ^ 27)).avg 864000) atTop ∧
    liminf ((binSched 2 (1 / 4) (2 ^ 27)).avg 864000) atTop ≤ limsup ((binSched 2 (1 / 4) (2 ^ 27)).avg 864000) atTop ∧
    limsup ((binSched 2 (1 / 4) (2 ^ 27)).avg 864000) atTop ≤ ENNReal.ofReal 34.41 := by
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_)
    (bound _ (1 / 4) (2 ^ 27) 864000 (by norm_num) (bin_req (by norm_num) _) (row_cond _ (by norm_num))),
    liminf_le_limsup, (bin_upper _ _ _ 25).trans (ENNReal.ofReal_le_ofReal row_upper)⟩
  have := logb_ge (r := len (1 / 4) (2 ^ 27) / len (1 / 4) 864000) (a := 80) (b := 11)
    (by norm_num) (by norm_num [len])
  rw [le_div_iff₀ (by norm_num)]; push_cast at this; linarith

theorem row_changes (r : ℕ) :
    ENNReal.ofReal 24.7 ≤ liminf ((binSched 2 (1 / 4) (2 ^ 27)).avgAt 864000 r 864000) atTop := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (boundAt _ (1 / 4) (2 ^ 27) 864000 r 864000 (by norm_num)
    (by norm_num) (bin_req (by norm_num) _) (row_cond _ (by norm_num)))
  have := logb_ge (r := len (1 / 4) (2 ^ 27) / len (1 / 4) (864000 + 864000 - 1)) (a := 69) (b := 11)
    (by norm_num) (by norm_num [len])
  rw [le_div_iff₀ (by norm_num)]; push_cast at this; linarith

end LowerBounds.Timelock.Far
