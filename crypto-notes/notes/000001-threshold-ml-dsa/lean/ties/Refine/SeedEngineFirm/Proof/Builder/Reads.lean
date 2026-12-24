import Refine.SeedEngineFirm.Proof.Builder.ReadsSlots
/-! # The rule on places, for a firm program -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
variable {c : Program}

/-- The rule on places, for places in the rings of a firm plan. -/
theorem admits_firm_rings {bits : ℕ} (h : ∀ s ∈ c.plan.steps.val, FirmRing bits s.ring ∧ s.round.val + 2 < 2 ^ 32) :
    firm.Program.admits_firm_run c = ok (decide (c.plan.checks.val = [] ∧ ∀ p < c.plan.steps.val.length, Admitted c.plan p)) :=
  admits_firm_run_eq fun s hs => ⟨(h s hs).1.no_six, (h s hs).2⟩

end Refine.SeedEngineFirm.Builder.Local
