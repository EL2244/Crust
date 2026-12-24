import Refine.SeedEngine.Proof.Ring.Batch
import Refine.SeedEngine.Proof.Ring.Levels
/-! # The check in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

theorem calls_on (w64' : Words64) (A : Plain I w val) (hw : w ≤ 64) {most : ℕ} (h : most ≤ w) (h56 : most ≤ 56) : CallsOn val I most := by
  intro n hn P f s hf
  have h1 := hf.ring.2.1
  refine ⟨fun st t i without ha ht g => ?_, fun l c σ hl hc hg => ⟨fun b hb => ?_, fun kept coin hk => ?_⟩, fun c σ hc => ⟨fun h0 => ?_, fun ho => ?_⟩⟩
  · obtain ⟨N, ring, rfl⟩ := hf.ring.1
    exact batch_spec w64' (by omega) hf.fit A hw (by omega) ring ha ht without g
  · exact values_spec w64' A hw h1 (by omega) (by omega) hf.fit hc hl hg b hb
  · exact fold_spec w64' A hw h1 (by omega) (by omega) hf.fit hc hl hg kept coin hk
  · exact left_spec A (by omega) hc h0 _
  · exact tested_spec w64' A (by omega) (by omega) hf.fit hc ho

theorem ringChecked_holds : RingChecked := fun w64' =>
  ⟨calls_on w64' plain32 (by norm_num) le_rfl (by norm_num), calls_on w64' plain64 le_rfl (by norm_num) le_rfl⟩

end Refine.SeedEngine.Polys.Ring
