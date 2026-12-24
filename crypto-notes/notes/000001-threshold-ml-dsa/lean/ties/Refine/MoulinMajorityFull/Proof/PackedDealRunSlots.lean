import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.PackedShapeSlots
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Rust.MoulinMajorityFull.Funs.PackedDeal
open Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem deal_slot_points_spec (k : Usize) (hk : 1 ≤ k.val) (hk' : k.val ≤ 256) :
    packed.deal.slot_points k ⦃ r => (∀ y ∈ r.val, FpOk y) ∧ r.val.map fpOf = slotPtsM P k.val ⦄ := by
  unfold packed.deal.slot_points packed.deal.slot_points_loop
  have hz : FpOk field.Fp.ZERO ∧ fpOf field.Fp.ZERO = 0 := by constructor <;> simp [FpOk, fpOf, field.Fp.ZERO]
  have hw : (alloc.vec.Vec.with_capacity field.Fp k).val.length < Usize.max := by simp only [Code.with_capacity_val]; scalar_tac
  step as ⟨o, ho⟩
  simp only [Code.with_capacity_val, List.nil_append] at ho
  refine span_loop _ (fun p (v : alloc.vec.Vec field.Fp) => 1 ≤ p ∧ (∀ y ∈ v.val, FpOk y) ∧ v.val.map fpOf = slotPtsM P p) _ _ _ _
    (by simpa using hk) ⟨by simp, by intro x hx; simp [ho] at hx; exact hx ▸ hz.1, by simp [ho, hz.2, slotPtsM, slotAt]⟩ ?_ ?_
  · intro s it it' v hs e ⟨h1, g, I⟩
    simp only [packed.deal.slot_points_loop.body, e, bind_tc_ok]
    have hs' : s.val < 256 := by omega
    have hv : v.val.length = s.val := by simpa [slotPtsM] using congrArg List.length I
    simp only [Std.lift, bind_tc_ok]
    have hc := pk_hcast_small s (by omega)
    have hb1 : (128#i64).val + (UScalar.hcast .I64 s).val ≤ I64.max := by rw [hc]; scalar_tac
    have hb2 : I64.min ≤ (128#i64).val + (UScalar.hcast .I64 s).val := by rw [hc]; scalar_tac
    step as ⟨i1, hi1⟩
    step with fpLaws.small i1 as ⟨x, hx, ex⟩
    step as ⟨w, hw'⟩
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · intro y hy; rw [hw', List.mem_append] at hy; rcases hy with hy | hy
      · exact g y hy
      · simp at hy; exact hy ▸ hx
    · rw [hw', List.map_append, I, List.map_singleton, show fpOf x = fpLaws.val x from rfl, ex, hi1, hc]
      simp [slotPtsM, List.range_succ, slotAt, show s.val ≠ 0 by omega]
  · intro it it' v e I
    simp only [packed.deal.slot_points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.2⟩
end Refine.MoulinMajorityFull.Packed
