import Graupel.Turns.Keys.Proof.Tokens.Relayed
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Graupel.Proof
/-! # After key generation, the strong forms with tokens: from stored shares to offsets -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Graupel.Proof.Two
open Graupel.Tamper (Change)
open Graupel.IdealKeygen (halves)
open WithTokens (low_facts)
theorem relays : Relayed := fun E _ Z o C fits B free => WithTokens.Relayed.relayed_le (rosters E Z C) caps 0
  Graupel.Release.Marks.given Change.passes Change.low (Change.records E (Z.f + 1) Z.N C) (·.disks E (Z.f + 1) Z.N C 0) Change.below
  (low o) halves IdealKeygen.below fits (none, []) (fun _ _ => rfl) (fun _ _ => rfl) Tamper.lifted_records
  (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E Z C).secret (low_facts m).2.1⟩) B (WithTokens.Avoids.resharing_eq ▸ free)
end Graupel.Turns.Keys.Strong.Tokens
