import MoulinMajority.Live.Hints.Proof.TablesGen
/-! # The weight of low places, from above -/
namespace MoulinMajority.Live.Hints
open Tables
theorem high_check : heavyCheck [] [] 0 1 0 78600 293166929108186804 = true := by decide +kernel
theorem low_le : cum (gen 1 1 ^ 1536) 78600 ≤ 0.000000242502 := (high_le (by norm_num) high_check).trans (by norm_num)
end MoulinMajority.Live.Hints
