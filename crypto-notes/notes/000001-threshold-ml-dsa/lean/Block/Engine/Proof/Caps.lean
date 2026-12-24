import Block.Engine.Proof.Rules
import Moulin.Proof.Engine.FormNormPair
/-! # The caps that depend on the constants of a session -/
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
open Classical Finset
open Moulin.Engine (lenSq len2_eq lenSq_nonneg)
variable {G : Setup} {D : Scene G}

def ctCap : Bool → ℕ | true => 656 | false => 176
theorem cts_subset (hL : D.L.Fits D.t) (h : D.L.block = false) :
    D.cts ⊆ univ.image fun k : Fin 176 => k.castLE (by norm_num) := fun k hk =>
  mem_image.2 ⟨⟨k, (mem_filter.1 hk).2.trans_le (hL.short h)⟩, mem_univ _, rfl⟩
theorem card_cts (hL : D.L.Fits D.t) : #D.cts ≤ ctCap D.L.block := by
  cases h : D.L.block
  · exact (card_le_card (cts_subset hL h)).trans (card_image_le.trans_eq (card_fin _))
  · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
theorem brief_cts (hL : D.L.Fits D.t) {ph : Fin 656 → O} (hp : Brief ph) :
    ((∑ k ∈ D.cts, lenSq (ph k) : ℤ) : ℝ) ≤ phaseCap D.L.block ^ 2 := by
  cases h : D.L.block
  · refine le_trans (Int.cast_le.2 ?_) hp.2
    rw [len2_eq, ← sum_image (f := fun k => lenSq (ph k)) (Fin.castLE_injective _).injOn]
    exact sum_le_sum_of_subset_of_nonneg (cts_subset hL h) fun _ _ _ => lenSq_nonneg _
  · refine le_trans (Int.cast_le.2 ?_) hp.1
    rw [len2_eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => lenSq_nonneg _
theorem normCap_pos (b : Bool) : 0 < normCap b := by cases b <;> norm_num [normCap]
theorem phaseCap_pos (b : Bool) : 0 < phaseCap b := by cases b <;> unfold phaseCap <;> positivity
theorem projCap_pos (b : Bool) : 0 < projCap b := by cases b <;> norm_num [projCap]
theorem projCap_le (b : Bool) : projCap b ≤ 2 ^ 133 := by cases b <;> norm_num [projCap]
/-- A rational bound on `phaseCap`. -/
def phaseTop : Bool → ℝ | true => 2 ^ 60 | false => 5968 * 10 ^ 14
theorem phaseCap_le (b : Bool) : phaseCap b ≤ phaseTop b := by
  cases b
  exacts [Moulin.Engine.Hiding.Lengths.pow_le, le_rfl]
end MoulinBlock.Engine
