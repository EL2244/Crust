import Refine.MoulinMajorityFull.Proof.PackedShapeCalls
import Refine.MoulinMajorityFull.Proof.PointsSpecBase
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ}

theorem pk_hcast_small (i : Usize) (h : i.val < 2 ^ 63) : (UScalar.hcast .I64 i).val = i.val := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem slots_past_val : packed.shape.SLOTS_PAST.val = 128 := by unfold packed.shape.SLOTS_PAST; rfl

def slotPtsM (m k : ℕ) : List (ZMod m) := (List.range k).map fun s => (slotAt s : ZMod m)

@[step] theorem slot_points_spec (L : Laws I m) (k : Usize) (hk : 1 ≤ k.val) (hk' : k.val ≤ 256) :
    packed.shape.slot_points I k ⦃ r => Goods L r.val ∧ r.val.map L.val = slotPtsM m k.val ⦄ := by
  unfold packed.shape.slot_points packed.shape.slot_points_loop
  obtain ⟨z, ez0, hz, ez⟩ := spec_imp_exists L.zero
  simp only [ez0, bind_tc_ok]
  have hw : (alloc.vec.Vec.with_capacity F k).val.length < Usize.max := by simp only [Code.with_capacity_val]; scalar_tac
  step as ⟨o, ho⟩
  simp only [Code.with_capacity_val, List.nil_append] at ho
  refine span_loop _ (fun p (v : alloc.vec.Vec F) => 1 ≤ p ∧ Goods L v.val ∧ v.val.map L.val = slotPtsM m p) _ _ _ _ (by simpa using hk)
    ⟨by simp, by intro x hx; simp [ho] at hx; exact hx ▸ hz, by simp [ho, ez, slotPtsM, slotAt]⟩ ?_ ?_
  · intro s it it' v hs e ⟨h1, g, I⟩
    simp only [packed.shape.slot_points_loop.body, e, bind_tc_ok]
    have hs' : s.val < 256 := by omega
    have hv : v.val.length = s.val := by simpa [slotPtsM] using congrArg List.length I
    simp only [Std.lift, bind_tc_ok]
    have hc := pk_hcast_small s (by omega)
    have hb1 : packed.shape.SLOTS_PAST.val + (UScalar.hcast .I64 s).val ≤ I64.max := by rw [slots_past_val, hc]; scalar_tac
    have hb2 : I64.min ≤ packed.shape.SLOTS_PAST.val + (UScalar.hcast .I64 s).val := by rw [slots_past_val, hc]; scalar_tac
    step as ⟨i1, hi1⟩
    step with L.small i1 as ⟨x, hx, ex⟩
    step as ⟨w, hw'⟩
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · intro y hy; rw [hw', List.mem_append] at hy; rcases hy with hy | hy
      · exact g y hy
      · simp at hy; exact hy ▸ hx
    · rw [hw', List.map_append, I, List.map_singleton, ex, hi1, slots_past_val, hc]
      simp [slotPtsM, List.range_succ, slotAt, show s.val ≠ 0 by omega]
  · intro it it' v e I
    simp only [packed.shape.slot_points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.2⟩
end Refine.MoulinMajorityFull.Packed
