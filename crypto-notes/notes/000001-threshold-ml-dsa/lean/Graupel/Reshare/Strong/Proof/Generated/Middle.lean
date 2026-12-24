import Graupel.Proof.IdealKeygen.Resharing.Middle
import Graupel.Proof.IdealKeygen.Resharing.Offsets
import Graupel.Proof.IdealKeygen.Strong.Known
import Graupel.Proof.IdealKeygen.Strong.Waits
import Graupel.Reshare.Strong.Proof.Plan
open Graupel.Proof
/-! # Graupel across resharing after the ideal key generation, by points: from the commitments down to the ideal signer -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper (Change)
open Graupel.IdealKeygen (Choice halves low_facts)
open Graupel.Reshare.AfterKeygen (store lifted_first)
theorem waited : Waits := fun E _ _ F C _ B => IdealKeygen.Strong.Waits.waits_le (rosters E C) (links F C) (2 ^ 32) Change.passes Change.low
  Change.below Choice.low halves IdealKeygen.below (store E C) B
theorem agrees : Agrees := fun E L _ F C _ B => IdealKeygen.Strong.Waits.agrees_le (rosters E C) (links F C) (2 ^ 32) Change.passes
  Change.low Change.below Choice.low halves IdealKeygen.below (Change.records E (L.t 0) (L.n 0) (bad C 0)) (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
  (fun _ _ _ m => (low_facts m).1) B
theorem freshly : Freshly := fun E _ _ _ C _ B => IdealKeygen.fresh_le (C := caps) (rosters E C) (2 ^ 32) Change.passes Change.low
  Choice.low Graupel.Release.Marks.given (fun d κ s => store E C d κ s) B
theorem relays : Relayed := fun E L _ _ C fits B => IdealKeygen.Resumed.relayed_le (C := caps) (rosters E C) (2 ^ 32) Change.passes
  Change.low (Change.records E (L.t 0) (L.n 0) (bad C 0)) (·.disks E (L.t 0) (L.n 0) (bad C 0) 0) Change.below Choice.low halves
  IdealKeygen.below Graupel.Release.Marks.given fits (none, []) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
  (lifted_first C) (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E C).secret (low_facts m).2.1⟩) B
theorem hop5 : Hop5 := fun E _ _ _ C fits _ pos rare B => IdealKeygen.five_le (C := caps) (rosters E C) (2 ^ 32) Change.passes Change.low
  Choice.low Graupel.Release.Marks.given fits le_rfl pos rare B
theorem known : Known := fun E L _ _ C fits B sound => IdealKeygen.Strong.Known.known_le (C := caps) (rosters E C) (2 ^ 32) Change.passes
  Change.low (·.disks E (L.t 0) (L.n 0) (bad C 0) 0) Change.below Choice.low halves IdealKeygen.below Change.shift Tamper.shifted fits le_rfl
  (fun _ _ => rfl) (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (Tamper.seedOf_add κ.x d.seed).symm) (fun _ _ => ⟨rfl, rfl⟩)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, (low_facts m).2.2.1, (low_facts m).1 ▸ rfl⟩) B sound
end Graupel.Reshare.Strong.Generated
