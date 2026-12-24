import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Statement.EngineSharedDrawn
/-! # `MoulinUnaided.Statement.EngineSharedDrawn`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common

/-- **The engine's theorem**, where a naming gives each signer of each task its matrix, with solvers and an ideal game that run
the written draw. -/
def ClaimSharedDrawnC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G) (ν : Shared.Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (Shared.gameC ν ρ (K.after ρ.lay)).chance A ≤ Shared.trapdoorTermsC ν ρ P A + soundnessError ρ.nb +
    factor ρ.nb * (Shared.hidingTermsC ν ρ P A + P.ideal.chance ((Shared.simulatorC ν ρ).run A))
end MoulinUnaided.Engine
