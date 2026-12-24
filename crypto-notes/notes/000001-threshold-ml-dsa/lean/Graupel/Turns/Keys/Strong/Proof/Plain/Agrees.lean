import Graupel.Proof.IdealKeygen.Strong.Waits
import Graupel.Turns.Keys.Proof.Tokens.Low
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
/-! # After key generation, the strong forms of Graupel: an attempt that the layer guard lists was closed by all honest
signers, at the point that they picked -/
namespace Graupel.Turns.Keys.Strong.Plain
open Graupel.Tamper (Change)
theorem agrees_holds : Agrees := fun E F T N o C _ B => IdealKeygen.Strong.Waits.agrees_le (rosters E T N C) (links F T N C) 0
  Change.passes Change.low Change.below (WithTokens.low o) IdealKeygen.halves IdealKeygen.below (Change.records E T N C) (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
  (fun _ _ _ m => (WithTokens.low_facts m).1) B
end Graupel.Turns.Keys.Strong.Plain
