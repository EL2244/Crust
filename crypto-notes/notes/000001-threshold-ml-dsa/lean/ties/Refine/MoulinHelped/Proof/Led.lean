import Rust.MoulinHelped.Funs
import Rust.Std.SpecFuns
import Rust.Std.SpecLoop
/-! # The test on the coordinator's batch and its set -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

theorem listed_spec (l : Slice U8) (s : U8) : moulin_helped.committee.lists l s ⦃ r => r = decide (s ∈ l.val) ⦄ := by
  unfold moulin_helped.committee.lists moulin_helped.committee.lists_loop
  refine index_loop _ (fun k (b : Bool) => b = decide (s ∈ l.val.take k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e I
    have hk : k.val < l.val.length := by simpa using hk
    simp only [moulin_helped.committee.lists_loop.body, e, bind_tc_ok]
    rw [List.take_succ_eq_append_getElem hk]
    split
    · exact (spec_ok _).2 ⟨_, rfl, (decide_eq_true (List.mem_append_left _ (of_decide_eq_true (I ▸ ‹b = true›)))).symm⟩
    · refine spec_bind (Slice.index_usize_spec l k hk) fun a ea => (spec_ok _).2 ⟨_, rfl, decide_eq_decide.2 ?_⟩
      rw [List.mem_append, List.mem_singleton, ea, or_iff_right fun c => ‹¬ b = true› (I.trans (decide_eq_true c)), eq_comm]
  · intro it it' b e I
    simp only [moulin_helped.committee.lists_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem led_spec (b : moulin_helped.deposit.Ready) (set : Slice U8) {z : Bool} (hz : b.batch.ch.is_party ⦃ (· = z) ⦄) (hf : b.batch.ch.group.f.val < 2 ^ 31) :
    b.led set ⦃ r => (r ↔ z = false ∧ (set.val = b.set.val ∨ b.batch.ch.group.old.val.length = b.batch.ch.group.f.val + 1)) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold moulin_helped.deposit.Ready.led
  refine spec_bind hz ?_
  rintro z rfl
  split
  · exact (spec_ok _).2 (by simp [*])
  dsimp only
  rw [Rust.slice_eq, bind_tc_ok]
  rw [show b.set.deref.val = b.set.val by simp [alloc.vec.Vec.deref]]
  split
  · exact (spec_ok _).2 (by simp_all)
  step as ⟨m, em⟩
  simp_all [UScalar.eq_equiv]
end Refine.Helped.Plan
