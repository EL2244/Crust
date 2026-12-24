-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Planes
/-! # The parts over F in the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify_registered
open Aggregate.Flat (part)
open Rust (range_loop)

theorem registered_over_f_spec : planes.registered_over_f ⦃ v =>
    v.val.map partN = listed part 256 ++ (List.range 4).map fun d => (252 + d, 12, 2 ^ d) ⦄ := by
  unfold planes.registered_over_f planes.registered_over_f_loop
  step with over_f_spec .Whole as ⟨v, hv⟩
  have hl : (listed part 256).length ≤ 256 := (List.length_filterMap_le _ _).trans (by simp)
  refine range_loop _ 4 (fun i (u : alloc.vec.Vec planes.Part) =>
    u.val.map partN = listed part 256 ++ (List.range i).map fun d => (252 + d, 12, 2 ^ d)) _ _ _ rfl (by simp)
    (by simpa [ringPart] using hv) ?_ ?_
  · intro i it it' u hi e hu
    simp only [planes.registered_over_f_loop.body, e, bind_tc_ok]
    step as ⟨π, hπ⟩
    have := pow_le hi.le
    step with shl32 1#u32 i (by simp; omega) (by omega) as ⟨k, hk⟩
    have : u.val.length < Usize.max := by
      have := congrArg List.length hu
      simp only [List.length_map, List.length_append, List.length_range] at this
      scalar_tac
    step as ⟨t, ht⟩
    refine ⟨t, rfl, ?_⟩
    rw [ht, List.map_append, hu, List.range_succ, List.map_append, List.append_assoc]
    simp [partN, hπ, hk]
  · intro it u e hu
    simp only [planes.registered_over_f_loop.body, e, bind_tc_ok]
    exact ⟨u, rfl, hu⟩

end Refine.FlatRegistered.Code
