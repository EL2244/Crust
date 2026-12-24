import MoulinUnaided.Statement.EngineDrawn
/-! # The engine's theorem with shared matrices and a written draw -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common

/-- **The engine's theorem**, where a naming gives each signer of each task its matrix, with solvers and an ideal game that run
the written draw. -/
def ClaimSharedDrawn : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G) (ν : Shared.Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (Shared.game ν ρ (K.after ρ.lay)).chance A ≤ Shared.trapdoorTerms ν ρ P A + soundnessError ρ.nb +
    factor ρ.nb * (Shared.hidingTerms ν ρ P A + P.ideal.chance ((Shared.simulator ν ρ).run A))
end MoulinUnaided.Engine
