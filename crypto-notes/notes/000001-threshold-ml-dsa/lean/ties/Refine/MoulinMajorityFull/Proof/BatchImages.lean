import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.SteerBase
import Refine.MoulinMajorityFull.Proof.Task
import Rust.MoulinMajorityFull.Funs.Batch
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem candidate_spec {T : Type} {all : Slice T} (c : Usize) (h : 2816 * (c.val + 1) ≤ all.val.length) :
    batch.candidate all c ⦃ s => s.val = all.val.slice (2816 * c.val) (2816 * (c.val + 1)) ∧ s.val.length = 2816 ⦄ := by
  unfold batch.candidate
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  step as ⟨st, hst⟩
  step as ⟨c1, hc1⟩
  step as ⟨en, hen⟩
  rw [hco] at hst hen
  have hle : en ≤ all.len := by scalar_tac
  rw [if_pos hle]
  step as ⟨s, hs⟩
  refine ⟨by rw [hs, hst, hen, hc1], ?_⟩
  rw [hs, hst, hen, hc1]; simp [List.slice, List.length_take, List.length_drop]; omega
end Refine.MoulinMajorityFull.Batch
