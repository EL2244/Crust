import MoulinUnaided.Statement.WireMoves
import MoulinUnaided.WireKeys.Main
import Moulin.IdealSigner.Main
/-! # The theorem on the moves of the forger on ideal keys -/
namespace MoulinUnaided

theorem wire_exchanged_moves : ExchangedMoves := fun f _ _ _ _ _ _ _ _ F₀ _ o _ h =>
  WireKeys.calls_alone (τ := τ) (Γ := suite f) F₀ (o' := o) h fun _ a => a
theorem wire_exchanged_secure : ExchangedSecure := fun f Q C K₀ X _ _ _ κ σ F₀ slot A α n M hs h1 hr a b c d e => by
  have h := (wire_exchanged f Q C K₀ X κ σ F₀ slot A hs).1
  have m := wire_exchanged_moves f Q K₀ X κ σ F₀ A
  have k := wire_secure (composes Moulin.IdealSigner.secure_classical) f Q C _ α n M h1 hr ⟨m _ _ a, m _ _ b⟩ (m _ _ c) (m _ _ d) e
  exact ⟨h.trans (by linarith [k.1]), h.trans (by linarith [k.2])⟩
end MoulinUnaided
