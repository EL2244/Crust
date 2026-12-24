import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Statement.JoinedParts
/-! # `MoulinUnaided.Statement.JoinedParts`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. This file has no claim. -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin MoulinUnaided.Joined
open EngineWire (Limits naming compileParts)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} (L : Limits) (n : ℕ)
  (A : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ))

def reducePartsC : Adversary (scheme Q) (Forgery τ) := translate Q (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulatorC (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (compileParts L A))
end MoulinUnaided.JoinedReal
