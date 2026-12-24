import Glaze.Game.Quantum.At228.Statement.HonestWhole
import Glaze.Game.Proof.Engine.SignsPath
import Glaze.Game.Quantum.At228.Engine.Main
import Glaze.Game.Quantum.At228.Statement.EngineWire
import Glaze.Game.Quantum.At228.Proof.Engine.SignsGlaze
/-! # Tools for the honest runs on the engine -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (rest setup)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228.OnEngine.Witness
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open MoulinUnaided.Engine.Witness (relays)
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (R Qa Qs Qr : ℕ) (J : Job Γ)

/-- The joined game of `Statement/Engine`, where the network wins if it returns a signature that the verifier accepts. -/
@[reducible] def signing : MoulinUnaided.Engine.Rest (setup Γ C R) (Option Sig) :=
  let K := rest (P := glaze Γ) C R (model₃ Γ Qa Qs Qr)
  ⟨K.σ, K.Z, K.Q, K.I, K.W, K.T, K.V, K.R, K.ν, K.init, K.answer, K.takes, K.enter, fun σ g => (decide ·) <$> returns J.M (fun ok _ => ok) σ g⟩
/-- A reply for the case, which does not come, that the engine's network refuses a move of the later game. -/
def blank : (y : Move (scheme₃ Γ)) → y.Reply
  | .oracle z => ((glaze Γ).ν z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none

end Glaze.Game.At228.OnEngine.Witness
