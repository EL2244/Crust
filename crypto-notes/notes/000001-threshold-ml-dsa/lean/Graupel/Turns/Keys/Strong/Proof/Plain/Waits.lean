import Graupel.Proof.IdealKeygen.Strong.Waits
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
/-! # After key generation, the strong forms of Graupel: committed values are chosen at their opening -/
namespace Graupel.Turns.Keys.Strong.Plain
open Graupel.Tamper (Change)
theorem waits_holds : Waits := fun E F T N o C _ B => IdealKeygen.Strong.Waits.waits_le (rosters E T N C) (links F T N C) 0
  Change.passes Change.low Change.below (WithTokens.low o) IdealKeygen.halves IdealKeygen.below (Change.store E T N C) B
end Graupel.Turns.Keys.Strong.Plain
