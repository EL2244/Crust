import Graupel.Proof.IdealKeygen.Known
import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.IdealKeygen.Resharing.Plan
open Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: from the commitments down to the ideal signer -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper (Change)
open Graupel.IdealKeygen (Choice halves low_facts)
theorem fits_rosters {E : Evaluator} {L : Line} {C : Finset (Seat L)} (fits : Fits C) : (rosters E C).Fits := by
  refine ⟨fun r => Two.Actual.fits _ _ _ E.host _ _ _ (fits.2 r).2.1 (fits.2 r).2.2 ?_, fun r => (fits.2 r).2.2, le_rfl⟩
  show #(kept C r) < L.t r
  unfold kept
  split_ifs with a b
  exacts [a ▸ fits.1, b, (fits.2 r).1]
theorem waited : Waits := fun E _ _ F C _ B => IdealKeygen.waits_le (rosters E C) (links F C) (2 ^ 32) Change.passes Change.low Change.below
  Choice.low halves IdealKeygen.below (store E C) B
theorem agrees : Agrees := fun E L _ F C _ B => IdealKeygen.agrees_le (rosters E C) (links F C) (2 ^ 32) Change.passes Change.low
  Change.below Choice.low halves IdealKeygen.below (Change.records E (L.t 0) (L.n 0) (bad C 0)) (fun _ _ => rfl)
  (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
  (fun _ _ _ m => (low_facts m).1) B
theorem freshly : Freshly := fun E _ _ _ C _ B => IdealKeygen.fresh_le (C := caps) (rosters E C) (2 ^ 32) Change.passes Change.low
  Choice.low Graupel.Release.given (fun d κ s => store E C d κ s) B
theorem hop5 : Hop5 := fun E _ _ _ C fits _ pos rare B => IdealKeygen.five_le (C := caps) (rosters E C) (2 ^ 32) Change.passes Change.low
  Choice.low Graupel.Release.given fits le_rfl pos rare B
theorem known : Known := fun E L _ _ C fits B => IdealKeygen.known_le (C := caps) (rosters E C) (2 ^ 32) Change.passes Change.low
  (·.disks E (L.t 0) (L.n 0) (bad C 0) 0) Change.below Choice.low halves IdealKeygen.below Change.shift Tamper.shifted fits le_rfl
  (fun _ _ => rfl) (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (Tamper.seedOf_add κ.x d.seed).symm) (fun _ _ h => h)
  (fun _ _ _ m => ⟨(low_facts m).1, (low_facts m).1, fun h => (low_facts m).2.2.1.trans (h.trans ((low_facts m).1 ▸ rfl))⟩) B
/-- The bounds on phases read the setup, the encryptions of zero and the allowed errors, and no later committee. -/
theorem ranged : Ranged := fun E L C ε pos right => by
  have e (κ) : (rosters E C).Exact κ ↔ (Graupel.rosters E (L.t 0) (L.n 0) (bad C 0)).Exact κ := ⟨fun h => ⟨h.table⟩, fun h => ⟨h.table⟩⟩
  simpa only [Seldom, IdealKeygen.Rare, e] using IdealKeygen.ranged E (L.t 0) (L.n 0) (bad C 0) ε pos right
end Graupel.Reshare.AfterKeygen
