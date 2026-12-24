import Rime.BoundSessions.Proof.Game.Base.Spec
import Rime.BoundSessions.Proof.HashBytes.Plan
import Rime.BoundSessions.Witness.Live.KeySteps
import Rime.BoundSessions.Witness.Live.Locks
import Rime.Witness.Game.Key
namespace Rime.BoundSessions.Live
export Rime.Live (rowToy)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model
export Rime.Model (Tests)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (Gt Wt e1 e2 e3 got0 parcel0)
end Rime.BoundSessions.Model.Wit
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
def held0 (i : Party (Gt C h F)) : Held (Gt C h F) := ⟨⟨i, 0, fun _ => 0⟩, 0, fun _ => 0⟩
def in1 (i : Party (Gt C h F)) : Run (Gt C h F) := .one 0 0 (e1 C h F i)
def in2 (i : Party (Gt C h F)) : Run (Gt C h F) := .two 0 0 0 (e1 C h F) (e2 C h F i)
def in3 (i : Party (Gt C h F)) : Run (Gt C h F) := .three 0 0 0 0 (e1 C h F) 0 0 (fun _ => 0) (e3 C h F i)
def four0 : Party (Gt C h F) → List Seed := Locks.entry (fun _ => 1) fun _ _ => 0
def in4 (i : Party (Gt C h F)) : Run (Gt C h F) := .four 0 0 0 0 0 0 (e3 C h F) (fun _ => 0) (got0 C h F i) (four0 C h F i)
def m3 (i : Party (Gt C h F)) : Message ρ (Wt C h F) := .three (e3 C h F i) ((above i).map fun j => parcel0 C h F j i)
end Rime.BoundSessions.Model.Wit
