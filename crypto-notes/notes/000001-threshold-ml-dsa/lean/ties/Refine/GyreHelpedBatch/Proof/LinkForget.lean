import Refine.GyreHelpedBatch.Proof.LinkParts
/-! # Erasing run keys -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem forget_run_spec (x : links.Links) : x.forget_run ⦃ x' => x'.lasting = x.lasting ⦄ := by
  unfold links.Links.forget_run
  have l0 : links.Links.forget_run_loop ⟨0#usize, x.run.len⟩ x.run ⦃ _ => True ⦄ := by
    unfold links.Links.forget_run_loop
    refine index_loop _ (fun _ (v : alloc.vec.Vec _) => v.val.length = x.run.val.length) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e h
      have hi : i.val < v.val.length := by scalar_tac
      simp only [links.Links.forget_run_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, wipe_bytes]
      change (do let (_, back) ← v.index_mut_usize i; ok (ControlFlow.cont (it', back (.repeat 32#usize 0#u8)))) ⦃ _ ⦄
      step as ⟨_, back, _, hb⟩
      exact ⟨_, rfl, by simp [hb, h]⟩
    · intro it it' v e _
      simp only [links.Links.forget_run_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  step with l0 as ⟨v⟩
end Refine.GyreHelpedBatch
