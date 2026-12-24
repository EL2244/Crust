import MoulinCores.Proof.Wire.Plan

/-! # The steps on messages, joined -/
namespace MoulinCores.Wire
open Common Finset

theorem realizes_of (h₁ : StepOuter) (h₂ : StepPads) (h₃ : StepLocks) (h₄ : StepRelay) : Translates := by
  intro p R C C' N A h h' m ε hp hR hC hC' hA
  have hc : #C ≤ p.f := hC' ▸ card_le_card hC
  obtain ⟨a, b⟩ := h₁ p R C C' N A hp hc
  have c := h₂ p R C C' ε (outer C N A) hp hR hC hC'
  have d := h₃ p R C C' ε (outer C N A) h' m hp hR hC hC' (b h h' m hA)
  have e := h₄ p R C C' N A hp hc
  linarith

theorem onMessages_of (h₁ : Translates) (h₂ : TranslatorCalls) (h₃ : Unforgeable) : UnforgeableOnMessages := by
  intro p R C C' N A h h' m ε α hp hR hC hC' hN h2 h1024 hA
  have hc : #C ≤ p.f := hC' ▸ card_le_card hC
  have a := h₁ p R C C' N A h h' m ε hp hR hC hC' hA
  have b := h₃ p C N (translate C C' N A) (h + 4 * m) (2 * m) α hp hc hN h2 h1024 (h₂ p R C C' N _ A h h' m hA)
  linarith

end MoulinCores.Wire
