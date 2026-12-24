import MoulinTracked.Proof.Lines35.HighTab

namespace MoulinTracked.Proof.Lines35.High

set_option maxRecDepth 100000

lemma blk9 : ∀ b ∈ blocks[9]?, b.OK := by decide +kernel
lemma blk10 : ∀ b ∈ blocks[10]?, b.OK := by decide +kernel
lemma blk11 : ∀ b ∈ blocks[11]?, b.OK := by decide +kernel
lemma blk12 : ∀ b ∈ blocks[12]?, b.OK := by decide +kernel

end MoulinTracked.Proof.Lines35.High
