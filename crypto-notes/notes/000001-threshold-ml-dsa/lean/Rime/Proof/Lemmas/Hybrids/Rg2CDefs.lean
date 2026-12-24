import Mathlib

open Real Finset Matrix
open scoped BigOperators

namespace Rime.Lemmas.Hybrids.Rg2C

def piInv (V : ℚ) : ℚ := 1 / (2 * (3141592 / 1000000) * V) ^ 128

theorem piInv_le {V : ℚ} (hV : 0 < V) : 1 / (2 * π * (V : ℝ)) ^ 128 ≤ (piInv V : ℝ) := by
  have hπ : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  unfold piInv
  push_cast
  refine one_div_le_one_div_of_le (by positivity) ?_
  refine pow_le_pow_left₀ (by positivity) ?_ 128
  have : (3141592 / 1000000 : ℝ) ≤ π := by norm_num at hπ ⊢; linarith
  nlinarith

end Rime.Lemmas.Hybrids.Rg2C
