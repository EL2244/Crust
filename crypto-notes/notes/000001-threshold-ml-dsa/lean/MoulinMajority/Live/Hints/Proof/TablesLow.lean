import MoulinMajority.Live.Hints.Proof.TablesGen
/-! # The weight of low places, from below -/
namespace MoulinMajority.Live.Hints
open Tables
theorem low_check : lowCheck 78600 293104064965566844 = true := by decide +kernel
theorem low_ge : (0.00000024245 : ℝ) ≤ cum (gen 1 0 ^ 1536) 78600 := le_trans (by norm_num) (le_low (by norm_num) low_check)
end MoulinMajority.Live.Hints
