import Refine.GlazeJoined.Statement.Steer
import Refine.GlazeJoined.Proof.Turn.Stretch
/-! # The rotation -/
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Glaze Finset

theorem rotates : Rotates := fun hw toss i b => by
  have len (a : Std.Array U8 64#usize) : a.to_slice.length = 64 := by simp
  constructor
  · unfold glaze_joined.rotation.expand
    refine Runs.step (spec_mono (Turn.seed_spec toss) fun a ha => ?_)
    simp only [lift, bind_tc_ok]
    have := expands hw a.to_slice i b (len a)
    rwa [to_slice_val, ha] at this
  · have nm : Named (Rust.toStr "glaze-joined/rotation-round") "glaze-joined/rotation-round" :=
      ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
    unfold glaze_joined.rotation.matrix
    refine Runs.step (spec_mono (Turn.seed_spec toss) fun a ha => ?_)
    simp only [lift, bind_tc_ok]
    have := Turn.reflections_runs hw a.to_slice i b (len a)
    rw [to_slice_val, ha] at this
    refine Runs.map this fun v r hr hv => ?_
    have h := expand_range (by simp [digest, Mldsa.read]) hr
    step with Turn.columns_spec h (Turn.expand_lifted hr) v.deref (by rw [deref_val]; exact hv) as ⟨c, hc⟩
    generalize e1 : (core.num.U16.to_le_bytes (UScalar.cast .U16 i)).to_slice = p
    generalize e2 : (core.num.U32.to_le_bytes (UScalar.cast .U32 b)).to_slice = q
    have ep : bytes p.val = two i.val := by
      rw [← e1, to_slice_val]; exact (u16_to_le _).trans (by rw [UScalar.cast_val_eq]; exact Turn.le_mod 2 _)
    have eq : bytes q.val = le 4 b.val := by
      rw [← e2, to_slice_val]; exact (u32_to_le _).trans (by rw [UScalar.cast_val_eq]; exact Turn.le_mod 4 _)
    have lp : p.val.length = 2 := by rw [← e1]; simp
    have lq : q.val.length = 4 := by rw [← e2]; simp
    step with draw_new_spec nm (Array.make 3#usize [toss.to_slice, p, q]).to_slice (by simp [lp, lq]) as ⟨d, g⟩
    rw [show parts _ = [bytes toss.val, two i.val, le 4 b.val] by simp [parts, ep, eq]] at g
    step with Turn.dithered_spec hw h c.deref ⟨by simpa [alloc.vec.Vec.val] using hc.1, by simpa only [alloc.vec.Vec.val, deref_val] using hc.2⟩ d g
      as ⟨o, d', ho⟩
    refine ⟨ho, fun x => le_of_eq_of_le (sum_congr rfl fun t ht => congrArg (· ^ 2) (sum_congr rfl fun j hj => ?_)) 
      (Turn.stretch h (stream cshake "glaze-joined/rotation-round" [bytes toss.val, two i.val, le 4 b.val]) x)⟩
    have := mem_range.1 ht
    have := mem_range.1 hj
    rw [getElem!_pos _ _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range]
    rfl

end Refine.GlazeJoined
