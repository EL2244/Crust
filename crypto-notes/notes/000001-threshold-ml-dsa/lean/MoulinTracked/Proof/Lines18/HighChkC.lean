import MoulinTracked.Proof.Lines18.HighTab

namespace MoulinTracked.Proof.Lines18.High

set_option maxRecDepth 100000

lemma blk18 : ∀ b ∈ blocks[18]?, b.OK := by decide +kernel
lemma blk19 : ∀ b ∈ blocks[19]?, b.OK := by decide +kernel
lemma blk20 : ∀ b ∈ blocks[20]?, b.OK := by decide +kernel
lemma blk21 : ∀ b ∈ blocks[21]?, b.OK := by decide +kernel
lemma blk22 : ∀ b ∈ blocks[22]?, b.OK := by decide +kernel
lemma blk23 : ∀ b ∈ blocks[23]?, b.OK := by decide +kernel
lemma blk24 : ∀ b ∈ blocks[24]?, b.OK := by decide +kernel
lemma blk25 : ∀ b ∈ blocks[25]?, b.OK := by decide +kernel
lemma blk26 : ∀ b ∈ blocks[26]?, b.OK := by decide +kernel

end MoulinTracked.Proof.Lines18.High
