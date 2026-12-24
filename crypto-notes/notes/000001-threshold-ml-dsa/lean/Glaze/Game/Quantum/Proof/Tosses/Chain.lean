import Glaze.Game.Quantum.Proof.Tosses.Plan
/-! # The chain of hops -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop

theorem nearby_of (h₁ : Secrets) (h₂ : Seconds) (h₃ : Prints) (h₄ : Settled) (h₅ : Packed) (h₆ : Values) (h₇ : Strings) (h₈ : Arrived) :
    Nearby := by
  intro P _ _ B v n sg b c
  have a₁ := h₁ P B v n b c
  have a₂ := h₂ P B v n b c
  have a₃ := h₃ P B v n b c
  have a₄ := h₄ P B v n b c
  have a₆ := h₆ P B v n b c
  have a₇ := h₇ P B v n b c
  have a₈ := h₈ P B v n b c
  dsimp only at a₁ a₂ a₃ a₄ a₆ a₇ a₈
  rw [h₅] at a₄ a₈
  unfold tossRoot tossPlain
  dsimp only
  generalize 2 * (P.N + 1) * (n + 2) = t at *
  obtain ⟨-, e₁, -⟩ := sg 1 t 0 (1 / Fintype.card P.Rnd) (by positivity)
  obtain ⟨-, -, -, c₂, -⟩ := sg 1 t 0 (1 / Fintype.card P.Fp) (by positivity)
  obtain ⟨-, -, -, -, -, -, f₃⟩ := sg 1 t (Fintype.card P.Fp) 0 le_rfl
  obtain ⟨x₆, e₆, -⟩ := sg 1 t 0 (1 / Fintype.card P.M) (by positivity)
  obtain ⟨x₇, e₇, -⟩ := sg 1 t 0 (n / Fintype.card P.M) (by positivity)
  have p (Γ : Game Unit (MoulinUnaided.EngineWire.Tosses.Call.Ans P) Bool) : 0 ≤ Γ.chance B := ENNReal.toReal_nonneg
  have k : (0 : ℝ) ≤ n ^ 2 / (2 * Fintype.card P.M) := by positivity
  have b₁ := chains.2.2.1 _ _ ((gameIn P false false).chance B) _ _ _
    (v.hideE 1 t (1 / Fintype.card P.Rnd) + v.collide 1 t (1 / Fintype.card P.Fp) + v.factor 1 t (Fintype.card P.Fp)) (by linarith) le_rfl a₁
  have b₂ := chains.2.1 _ _ _ _ _ _ _ (p _) (add_nonneg (p _) e₆) (by linarith) x₆ b₁ a₆
  have b₃ := chains.2.1 _ _ _ _ _ _ _ (p _) (add_nonneg (p _) (add_nonneg e₇ k)) (by linarith) x₇ b₂ a₇
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl b₃
end Glaze.Game.Quantum.Tossing
