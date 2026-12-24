import Pingo.Coin.Statement.Rows

/-! # The logarithm of 2 to 25 places -/
noncomputable section
namespace Pingo.Coin.Proof
open Finset

/-- A lower bound on `ln 2`. -/
def logLo : ℚ := 6931471805599453094172321 / 10 ^ 25
/-- An upper bound on `ln 2`. -/
def logHi : ℚ := 6931471805599453094172322 / 10 ^ 25

/-- The first 100 terms of the series of `-ln (1 - x)` at `x = 1/2`. -/
def series : ℚ := ∑ i ∈ range 100, (1 / 2 : ℚ) ^ (i + 1) / (i + 1)

lemma series_mem : logLo + 1 / 2 ^ 100 < series ∧ series + 1 / 2 ^ 100 < logHi := by decide +kernel

lemma log_near : |(series : ℝ) - Real.log 2| ≤ 1 / 2 ^ 100 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 100
  have e : Real.log (1 - 1 / 2) = -Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have s : (series : ℝ) = ∑ i ∈ range 100, (1 / 2 : ℝ) ^ (i + 1) / (i + 1) := by
    unfold series; push_cast; rfl
  rw [e, ← s, ← sub_eq_add_neg] at h
  refine h.trans (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

lemma logLo_lt : (logLo : ℝ) < Real.log 2 := by
  have h := abs_le.1 log_near
  have a : ((logLo + 1 / 2 ^ 100 : ℚ) : ℝ) < (series : ℝ) := by exact_mod_cast series_mem.1
  push_cast at a
  linarith [h.2]

lemma lt_logHi : Real.log 2 < (logHi : ℝ) := by
  have h := abs_le.1 log_near
  have a : ((series + 1 / 2 ^ 100 : ℚ) : ℝ) < (logHi : ℝ) := by exact_mod_cast series_mem.2
  push_cast at a
  linarith [h.1]

lemma log_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma delta_pos : 0 < delta := div_pos log_pos (by norm_num)

end Pingo.Coin.Proof
