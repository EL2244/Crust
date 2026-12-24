import MoulinCores.Proof.Wire.Join
import MoulinCores.Proof.Wire.OuterGame
import MoulinCores.Proof.Wire.Pads
import MoulinCores.Proof.Wire.Locks
import MoulinCores.Proof.Wire.Relay

/-! # The second kind on messages -/
namespace MoulinCores.Wire

theorem realizes : Translates := realizes_of stepOuter stepPads stepLocks stepRelay
theorem onMessages (h : Unforgeable) : UnforgeableOnMessages := onMessages_of realizes translatorCalls h
theorem numbers (h₀ : InNumbers) : NumbersOnMessages := fun p R C C' N A h h' m ε a hp hR hC hf hQ hT hA => by
  have r := realizes p R C C' N A h h' m ε hp hR hC hf hA
  have n := h₀ p C N (translate C C' N A) _ _ a hp (hf ▸ Finset.card_le_card hC) hQ hT (translatorCalls p R C C' N _ A h h' m hA)
  linarith

end MoulinCores.Wire
