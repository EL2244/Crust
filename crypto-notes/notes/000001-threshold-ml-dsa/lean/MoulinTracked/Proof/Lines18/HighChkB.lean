import MoulinTracked.Proof.Lines18.HighTab

namespace MoulinTracked.Proof.Lines18.High

set_option maxRecDepth 100000

lemma blk9 : ∀ b ∈ blocks[9]?, b.OK := by decide +kernel
lemma blk10 : ∀ b ∈ blocks[10]?, b.OK := by decide +kernel
lemma blk11 : ∀ b ∈ blocks[11]?, b.OK := by decide +kernel
lemma blk12 : ∀ b ∈ blocks[12]?, b.OK := by decide +kernel
lemma blk13 : ∀ b ∈ blocks[13]?, b.OK := by decide +kernel
lemma blk14 : ∀ b ∈ blocks[14]?, b.OK := by decide +kernel
lemma blk15 : ∀ b ∈ blocks[15]?, b.OK := by decide +kernel
lemma blk16 : ∀ b ∈ blocks[16]?, b.OK := by decide +kernel
lemma blk17 : ∀ b ∈ blocks[17]?, b.OK := by decide +kernel

end MoulinTracked.Proof.Lines18.High
