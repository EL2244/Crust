import Graupel.Proof.IdealKeygen.Known
import Graupel.Turns.Keys.Proof.Tokens.Low
import Graupel.Turns.Keys.Strong.Proof.Plain.Plan
open Graupel.Proof
/-! # After key generation, the strong forms of Graupel: from stored shares to offsets -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper (Change)
open WithTokens (low low_facts)
theorem relayed_holds : Relayed := fun E _ T N o C fits B free => IdealKeygen.relayed_le (C := caps) (rosters E T N C) 0 Change.passes
  Change.low (Change.records E T N C) (·.disks E T N C 0) Change.below (low o) IdealKeygen.halves IdealKeygen.below
  Release.Marks.given fits (none, []) (fun _ _ => rfl) (fun _ _ => rfl) Tamper.lifted_records
  (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E T N C).secret (low_facts m).2.1⟩) B (Tamper.resharing_eq ▸ free)
end Graupel.Turns.Keys.Strong.Plain
