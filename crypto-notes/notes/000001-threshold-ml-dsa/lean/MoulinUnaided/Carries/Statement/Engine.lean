import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Statement.Engine
/-! # `MoulinUnaided.Statement.Engine`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Engine
open Classical Finset

/-- The claim of `ClaimC`, where a naming gives each signer of each task its matrix `W`, so that committees may share matrices. The
naming must suit every task, so names by index serve only when the first honest party of each committee has an index
that no corrupt party has. For many keys, Game 4 of proofs/moulin-unaided.md guesses the key generation instead. -/
def ClaimSharedC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (ν : Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → let P := K.after ρ.lay
  (gameC ν ρ P).chance A ≤
    trapdoorTermsC ν ρ P A + soundnessError ρ.nb + factor ρ.nb * (hidingTermsC ν ρ P A + P.ideal.chance ((Shared.simulatorC ν ρ).run A))
end MoulinUnaided.Engine
