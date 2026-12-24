import Aggregate.Inner.Proof.Unpack.SpareRows
import Aggregate.Inner.Proof.Unpack.SpareU0
import Aggregate.Inner.Proof.Unpack.SpareU2
import Aggregate.Inner.Statement.Slots

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode.Spare

theorem check_ok : (slotCirc m).check z := by
  refine check_of_parts m z (fun u hu => ?_) (fun x hx => ?_) ?_ ?_ ?_ ?_ ?_
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with ((hu | rfl) | hu) | hu
    · exact unitB_ok u z (List.all_eq_true.1 u0_ok u hu)
    · exact unitB_ok _ z u1_ok
    · exact unitB_ok u z (List.all_eq_true.1 u2_ok u hu)
    · exact unitB_ok u z (List.all_eq_true.1 u3_ok u hu)
  · rw [sL_eq] at hx
    simp only [sibAnds8, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | (((hx | hx) | hx) | hx)
    · exact andB_ok row0_ok x hx
    · exact andB_ok glue_ok x hx
    · exact andB_ok sel_ok x hx
    · exact andB_ok step1_ok x hx
    · exact andB_ok step2_ok x hx
    · exact andB_ok step3_ok x hx
    · exact andB_ok step4_ok x hx
  · rw [sL_eq]; exact eqW_eq col_ok
  · rw [sL_eq]; exact eqW_eq sp_ok
  · rw [sL_eq]; exact eqW_eq sign_ok
  · rw [decodeAnds_eq]; exact andB_ok dec_ok
  · rw [countAnds_eq]; exact andB_ok cnt_ok

theorem planes_ok : (List.range 256).all (fun u =>
    (List.range 100).all (fun π => decide (plane (blk z) π u = 0)) &&
    (List.range 6).all (fun k => decide (yv (blk z) k u = q - 1) &&
      decide (plane (blk z) (122 + 24 * k) u = 0)) &&
    (List.range 4).all (fun e => decide (plane (blk z) (252 + e) u = 0))) = true := by decide +kernel

theorem spare_ok : m.length = 37 ∧ (slotCirc m).check z ∧ ∀ u < 256,
    (∀ π < 100, plane (blk z) π u = 0) ∧
    (∀ k < 6, yv (blk z) k u = q - 1 ∧ plane (blk z) (122 + 24 * k) u = 0) ∧
    ∀ e < 4, plane (blk z) (252 + e) u = 0 := by
  refine ⟨by decide +kernel, check_ok, fun u hu => ?_⟩
  have h := List.all_eq_true.1 planes_ok u (List.mem_range.2 hu)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Aggregate.Iop.Decode.Spare
