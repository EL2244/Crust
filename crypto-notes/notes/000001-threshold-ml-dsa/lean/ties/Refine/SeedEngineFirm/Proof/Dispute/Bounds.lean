import Refine.SeedEngineFirm.Proof.Dispute
import Refine.SeedEngineFirm.Proof.Dispute.Bounds.Steps
import Refine.SeedEngineFirm.Proof.Dispute.Bounds.Answers
/-! # Steps and answers are bounded -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)

theorem bounds_on {R T : Type} [CommRing R] {D : ℕ → Dead R T} {I : field.Whole T}
    (L : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I) : BoundsOn D := fun v len h s t =>
  have F := h.facts s
  ⟨begin_within F, fun _ _ _ _ _ _ _ a b c => take_within F a b c, fun _ _ q ho => answer_lt (L v len h t) F (t.facts (L v len h t) h) ho q⟩
theorem _root_.Refine.SeedEngineFirm.Proof.bounds_holds : Bounds := fun W =>
  ⟨bounds_on fun _ _ h _ => lawsK W h.valid, bounds_on fun _ _ h _ => lawsF W h.valid, bounds_on fun _ _ h _ => lawsP W h.valid,
    bounds_on fun _ _ h t => lawsL W h.valid (h.test t)⟩

end Refine.SeedEngineFirm.Dispute
