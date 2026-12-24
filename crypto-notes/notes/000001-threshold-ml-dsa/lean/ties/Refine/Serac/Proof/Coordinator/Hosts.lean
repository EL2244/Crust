import Refine.Serac.Proof.Coordinator.Fail
import Refine.Serac.Proof.Coordinator.Pass
/-! # Rounds, passes and failures of a batch -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Hosting
variable [X : serac.Ext]
theorem hosts_holds : Hosts := by
  intro W c hc hr
  have room := hr.1
  simp only [board, List.length_map] at room
  refine ⟨discard_spec c hc, fun ended he => ⟨fail_spec c ended hc (by omega) he, fun answers => ?_⟩, fun messages => ?_⟩
  · obtain ⟨r, er, h⟩ := spec_imp_exists (deposits_spec W c ended answers hc he)
    unfold Coordinator.passed
    rcases r with v | e <;> rcases es : (board c).deposits c ended (strings answers.val) with e' | l <;> simp only [es, Matches] at h ⊢
    · intro w ew seen hs
      simp only [er, bind_tc_ok]
      exact pass_spec c w v l seen hc hr ew (h w ew) hs
    · simp only [er, bind_tc_ok]
      exact spec_bind (fail_spec c ended hc (by omega) he) fun d hd => (spec_ok _).2 ⟨by rw [h], hd⟩
  · rcases ew : c.work with _ | w
    · simp [Coordinator.batch, ew]
    · intro answer relay ended e1 e2
      rcases answer with _ | _ <;> exact batch_spec c hc (by omega) messages w ew _ relay ended e1 e2

end Refine.Serac.Proof.Coord
