import Glaze.Finer.Game.Statement.WiredClaims
-- A copy of `Glaze.Game.Proof.Generated.WireTop` for cells of 11 bits and more signers.
/-! # The three steps give the claim on signatures and a KEM -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec

theorem unforgedWired_of (h₁ : Served) (h₂ : Provides) (h₃ : Seals) (h₄ : Unforged) : UnforgedWired := by
  intro Γ π _ test C n Qr R _ R₀ U j A n' ready sub cnt
  obtain ⟨a₃, c₃⟩ := h₃ Γ π test C n Qr R R₀ A ready.row.1 cnt
  have a₄ := (h₄ Γ test C n' Qr R R₀ U j _ ready sub c₃).1
  have a₂ := h₂ Γ π R₀ C (client R₀ C test n Qr R A)
  rw [h₁]
  have e : generated test C n' Qr R R₀ (wiring R₀ C test n Qr A) = generated test C n Qr R R₀ (wiring R₀ C test n Qr A) := rfl
  linarith

end Glaze.Game.Generated
