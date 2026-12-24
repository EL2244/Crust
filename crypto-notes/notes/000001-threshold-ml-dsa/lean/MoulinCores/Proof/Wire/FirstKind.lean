import MoulinCores.Proof.Wire.FirstJoin
import MoulinCores.Proof.Wire.FirstBoard
import MoulinCores.Proof.Wire.Ends

/-! # The first kind on messages -/
namespace MoulinCores.Wire.First

theorem realizes : Translates := realizes_of stepBoard stepEnds
theorem onMessages (h : Unforgeable) : UnforgeableOnMessages := onMessages_of realizes translatorCalls h
theorem numbers (h₀ : InNumbers) : NumbersOnMessages := fun p R panel C C' N A h h' m ε a hp hR hC hf hQ hT hA => by
  have r := realizes p R panel C C' N A h h' m ε hp hR hC hf hA
  have n := h₀ p C N (translate panel C C' N A) _ _ a hp (hf ▸ Finset.card_le_card hC) hQ hT (translatorCalls p R panel C C' N _ A h h' m hA)
  linarith

end MoulinCores.Wire.First
