import Refine.GyreHelpedBatch.Proof.EngineTop
/-! # The guards on a program -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

theorem guards_hold : Guards := by
  intro w X P I x
  refine ⟨?_, fun geo v p f n ha hf sv sc sr h => ?_⟩
  · unfold engine.Helper.program_mut
    rw [step_passed, bind_tc_ok]
    by_cases h : x.step = .Passed
    · rw [if_pos (by simpa using h), WP.spec_ok]
      exact (if_pos h).mpr ⟨rfl, fun o => by cases o <;> rfl⟩
    · rw [if_neg (by simpa using h), WP.spec_ok]
      exact (if_neg h).mpr ⟨rfl, fun _ => rfl⟩
  · have big := w.max
    have kp : keptIn v.val ≤ v.val.length := List.countP_le_length
    rw [GyreHelped.Small] at sv
    unfold engine.Helper.ask
    simp only [ha, hf, uncurry, shows.Fresh.taken, bind_tc_ok]
    split
    · exact (WP.spec_ok _).2 rfl
    rename_i c
    obtain ⟨ne, h⟩ := h.resolve_left (by simpa using c)
    step as ⟨e, he⟩
    rw [if_neg (by rw [he, List.isEmpty_iff]; exact ne)]
    step with ask_loop0_spec v as ⟨k, hk⟩
    step as ⟨i4, h4⟩
    split
    · exact (WP.spec_ok _).2 rfl
    rename_i c4
    step as ⟨i6, h6⟩
    rw [if_pos (by
      simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at c4 h4 ⊢; omega)]
    exact (WP.spec_ok _).2 rfl
end Refine.GyreHelpedBatch
