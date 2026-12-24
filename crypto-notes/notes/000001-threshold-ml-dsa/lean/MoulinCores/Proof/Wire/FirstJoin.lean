import MoulinCores.Proof.Wire.FirstPlan

/-! # The steps on messages of the first kind, joined -/
namespace MoulinCores.Wire.First
open Common Finset

theorem realizes_of (h₁ : StepBoard) (h₂ : StepEnds) : Translates := by
  intro p R panel C C' N A h h' m ε hp hR hC hC' hA
  obtain ⟨D, a, b, c⟩ := h₂ p R panel C C' N A hp hC hC'
  have d := h₁ p R panel C C' ε D h' m hp hR hC hC' (a h h' m hA)
  linarith

theorem onMessages_of (h₁ : Translates) (h₂ : TranslatorCalls) (h₃ : Unforgeable) : UnforgeableOnMessages := by
  intro p R panel C C' N A h h' m ε α hp hR hC hC' hN h2 h1024 hA
  have hc : #C ≤ p.f := hC' ▸ card_le_card hC
  have a := h₁ p R panel C C' N A h h' m ε hp hR hC hC' hA
  have b := h₃ p C N (translate panel C C' N A) (h + 4 * m) m α hp hc hN h2 h1024 (h₂ p R panel C C' N _ A h h' m hA)
  linarith

end MoulinCores.Wire.First
