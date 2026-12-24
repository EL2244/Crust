import MoulinUnaided.Proof.OneKey.Top
import MoulinUnaided.Statement.MadeKeys
/-! # The claims under made keys, from the step to a random function -/
noncomputable section
namespace MoulinUnaided.MadeKeys
open Common MoulinUnaided.OneKey
theorem secure (hT : ToRandom) (hS : OneKey.ToScheme) (hN : OneKey.Counted) (hC : MoulinUnaided.Secure) : Secure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p α b ok hQ hα le
  obtain ⟨h₁, h₂⟩ := scheme_le _ hN hC b hQ hα le
  have e := hT Q Z C R T L n K₀ X κ σ party F₀ Ψ A
  exact ⟨e.trans (add_le_add_left (random_total _ hS b ok h₁) _), e.trans (add_le_add_left (random_total _ hS b ok h₂) _)⟩
theorem figure (hT : ToRandom) (hF : OneKey.Figure) : Figure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p b ok caps
  obtain ⟨-, h₁, h₂⟩ := hF Q Z C R T L n _ k s m w p b ok caps
  have e := hT Q Z C R T L n K₀ X κ σ party F₀ Ψ A
  have sum {f r t a c y z : ℝ} (e : f ≤ r + t) (h : r ≤ a + c + y + z) : f ≤ t + a + c + y + z := by linarith
  exact ⟨sum e h₁, sum e h₂⟩
end MoulinUnaided.MadeKeys
