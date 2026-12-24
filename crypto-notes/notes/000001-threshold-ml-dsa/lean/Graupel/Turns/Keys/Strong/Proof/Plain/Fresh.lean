import Graupel.Proof.IdealKeygen.Waits
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
/-! # After key generation, the strong forms of Graupel: draws that are read once are fresh draws -/
namespace Graupel.Turns.Keys.Strong.Plain
open Graupel.Tamper (Change)
theorem fresh_holds : Fresh := fun E _ T N o C _ B => IdealKeygen.fresh_le (C := caps) (rosters E T N C) 0 Change.passes Change.low
  (WithTokens.low o) Release.Marks.given (fun d κ s => d.store E T N C κ s) B
end Graupel.Turns.Keys.Strong.Plain
