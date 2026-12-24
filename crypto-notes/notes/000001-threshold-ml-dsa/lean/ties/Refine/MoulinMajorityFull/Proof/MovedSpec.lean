import Refine.MoulinMajorityFull.Proof.MovedLoops
import Refine.MoulinMajorityFull.Proof.MovedRho
import Refine.MoulinMajorityFull.Proof.MovedWeights
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

@[step] theorem Moved.new_spec (sums : alloc.vec.Vec field.Fp) (dw : alloc.vec.Vec field.Fq)
    (h : 1280 ≤ sums.val.length) (g : ∀ a ∈ sums.val, FpOk a) :
    moved.Moved.new (sums, dw) ⦃ r => r.dq.val.length = 1280 ∧ (∀ a ∈ r.dq.val, FqOk a) ∧
      (∀ i < 1280, valAt fqOf r.dq.val i = narrowQ (valAt fpOf sums.val i)) ∧ r.db.val = sums.val.drop 1280 ∧
      r.dw = dw ⦄ := by
  have hB : moved.BASE.val = 1280 := by unfold moved.BASE; rfl
  unfold moved.Moved.new
  step as ⟨dq, hdq⟩
  · rfl
  have hz0 : FqOk field.Fq.ZERO := by unfold FqOk field.Fq.ZERO; simp
  step with Moved.new_loop_spec sums dq moved.BASE (by omega) (by simp [hdq]) g
    (fun a ha => by rw [hdq, List.mem_replicate] at ha; exact ha.2 ▸ hz0) as ⟨dq1, q1, q2, q3⟩
  step as ⟨s, hs1⟩
  step as ⟨v, hv⟩
  · intro x _; rfl
  refine ⟨by rw [q1, hdq, List.length_replicate, hB], q2, fun i hi => q3 i (by omega), ?_⟩
  rw [← hB, ← hs1, hv]
  rfl

@[step] theorem rows_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)
    (weights : alloc.vec.Vec (Array I16 1280#usize)) (x masks : Slice F) (hx : 1280 ≤ x.val.length)
    (gx : ∀ a ∈ x.val, L.good a) (gm : ∀ a ∈ masks.val, L.good a) :
    moved.rows I weights x masks ⦃ r => r.val.length = min weights.val.length masks.val.length ∧
      (∀ a ∈ r.val, L.good a) ∧ ∀ l < r.val.length, valAt L.val r.val l =
        ∑ i ∈ range 1280, (weightAt weights l i : ZMod m) * valAt L.val x.val i + valAt L.val masks.val l ⦄ := by
  unfold moved.rows
  dsimp only
  step as ⟨c, hc⟩
  have e : c.val = min weights.val.length masks.val.length := by
    rw [hc]; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> scalar_tac
  simp only [show moved.BASE = 1280#usize by unfold moved.BASE; rfl]
  step as ⟨x1, hx1⟩
  simp only [secret.Secret.new, bind_tc_ok]
  have lx : x1.val.length = 1280 := by rw [hx1]; simp; omega
  have vx (i : ℕ) (hi : i < 1280) : valAt L.val x1.val i = valAt L.val x.val i := by
    rw [valAt_getElem _ _ (by omega), valAt_getElem _ _ (by omega)]; simp [hx1]
  step with rows_outer_spec L weights masks x1 c ⟨by omega, by omega⟩ lx
    (fun a ha => gx a (by rw [hx1] at ha; exact List.mem_of_mem_take ha)) gm
    (alloc.vec.Vec.with_capacity F c) (alloc.vec.Vec.with_capacity F 1280#usize) (by simp [alloc.vec.Vec.with_capacity])
    as ⟨r, r1, r2, r3⟩
  refine ⟨r1.trans e, r2, fun l hl => ?_⟩
  rewrite [r3 l (by omega)]
  refine congrArg (· + valAt L.val masks.val l) (Finset.sum_congr rfl fun i hi => ?_)
  rewrite [vx i (Finset.mem_range.1 hi)]
  rfl

def T26Holds (d : moved.Moved) (weights : alloc.vec.Vec (Array I16 1280#usize)) (y : Slice field.Fp)
    (yq : Slice field.Fq) (l : ℕ) : Prop :=
  narrowQ (valAt fpOf y.val l - valAt fpOf d.db.val l) -
      ∑ i ∈ range 1280, (weightAt weights l i : Fq) * valAt fqOf d.dq.val i =
    valAt fqOf yq.val l + (∑ i ∈ range 1280, (weightAt weights l i : Fq) * valAt fqOf d.dw.val i +
      valAt fqOf d.dw.val (1280 + l))

open Classical in
@[step] theorem Moved.test_spec (d : moved.Moved) (weights : alloc.vec.Vec (Array I16 1280#usize))
    (y : Slice field.Fp) (yq : Slice field.Fq) (hw : weights.val.length = 21) (hq : d.dq.val.length = 1280)
    (hd : 1301 ≤ d.dw.val.length) (hb : 21 ≤ d.db.val.length) (hy : 21 ≤ y.val.length) (hyq : 21 ≤ yq.val.length)
    (gq : ∀ a ∈ d.dq.val, FqOk a) (gw : ∀ a ∈ d.dw.val, FqOk a) (gb : ∀ a ∈ d.db.val, FpOk a)
    (gy : ∀ a ∈ y.val, FpOk a) (gyq : ∀ a ∈ yq.val, FqOk a) :
    moved.Moved.test d weights y yq ⦃ r => r = if ∀ l < 21, T26Holds d weights y yq l then core.result.Result.Ok ()
      else core.result.Result.Err (End.Failed .SharesModQ) ⦄ := by
  have hB : moved.BASE = 1280#usize := by unfold moved.BASE; rfl
  have hC : moved.CHECKS = 21#usize := by unfold moved.CHECKS; rfl
  have z0 : FqOk field.Fq.ZERO ∧ fqOf field.Fq.ZERO = 0 := by
    have h := fq_zero
    rw [spec_ok] at h
    simpa [field.Fq.Insts.Moulin_majority_fullFieldScalar.ZERO, field.Fq.ZERO] using h
  unfold moved.Moved.test
  simp only [hB, hC]
  step as ⟨s1, hs1⟩
  have l1 : s1.val = List.replicate 21 field.Fq.ZERO := by rw [hs1]; simp
  have hdq : (alloc.vec.Vec.deref d.dq).val = d.dq.val := by simp [alloc.vec.Vec.deref]
  have hdw : (alloc.vec.Vec.deref d.dw).val = d.dw.val := by simp [alloc.vec.Vec.deref]
  step with rows_spec fqLaws weights (alloc.vec.Vec.deref d.dq) s1 (by rw [hdq]; omega) (by rw [hdq]; exact gq)
    (by rw [l1]; intro a ha; rw [List.eq_of_mem_replicate ha]; exact z0.1) as ⟨mv, m1, m2, m3⟩
  step as ⟨s3, hs3⟩
  step with rows_spec fqLaws weights (alloc.vec.Vec.deref d.dw) s3 (by rw [hdw]; omega) (by rw [hdw]; exact gw)
    (by rw [hs3]; exact fun a ha => gw a (List.mem_of_mem_drop ha)) as ⟨hn, n1, n2, n3⟩
  have ml : 21 ≤ mv.val.length := by rw [m1, l1]; simp [hw]
  have nl : 21 ≤ hn.val.length := by rw [n1, hs3]; simp [hw]; omega
  step with test_loop_spec d.db y yq mv hn 21#usize (by simpa using hb) (by simpa using hy) (by simpa using hyq)
    (by simpa using ml) (by simpa using nl) gb gy gyq m2 n2 as ⟨h, hh⟩
  have v1 (l : ℕ) (hl : l < 21) : valAt fqOf s1.val l = 0 := by
    rw [l1, valAt_getElem _ _ (by simpa using hl), List.getElem_replicate]; exact z0.2
  have v3 (l : ℕ) : valAt fqOf s3.val l = valAt fqOf d.dw.val (1280 + l) := by
    rw [hs3]; simp [valAt, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : (∀ l < 21, RowHolds d.db.val y.val yq.val mv.val hn.val l) ↔ ∀ l < 21, T26Holds d weights y yq l := by
    refine forall₂_congr fun l hl => ?_
    simp only [fqLaws_val, hdq, hdw] at m3 n3
    unfold RowHolds T26Holds
    rw [m3 l (by omega), n3 l (by omega), v1 l hl, v3 l, add_zero]
  simp only [check, holds, bind_tc_ok]
  by_cases hall : ∀ l < 21, T26Holds d weights y yq l
  · rw [if_pos (hh.2 (key.2 hall))]
    exact (spec_ok _).2 (by rw [if_pos hall])
  · have hf : h = false := by
      cases h
      · rfl
      · exact absurd (key.1 (hh.1 rfl)) hall
    simp only [hf, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (by rw [if_neg hall])

@[step] theorem Moved.share_spec (d : moved.Moved) (mq : Slice field.Fq) (gm : ∀ a ∈ mq.val, FqOk a)
    (gq : ∀ a ∈ d.dq.val, FqOk a) (gw : ∀ a ∈ d.dw.val, FqOk a) :
    moved.Moved.share d mq ⦃ r => r.val.length = min (min mq.val.length d.dq.val.length) d.dw.val.length ∧
      (∀ a ∈ r.val, FqOk a) ∧ ∀ i < r.val.length,
        valAt fqOf r.val i = valAt fqOf mq.val i + valAt fqOf d.dq.val i + valAt fqOf d.dw.val i ⦄ := by
  unfold moved.Moved.share moved.Moved.shared
  dsimp only
  step as ⟨c1, hc1⟩
  step as ⟨c, hc⟩
  have e : c.val = min (min mq.val.length d.dq.val.length) d.dw.val.length := by
    rw [hc, hc1]; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> simp_all <;> omega
  simp only [secret.Secret.new, bind_tc_ok]
  step with Moved.shared_loop_spec d mq (alloc.vec.Vec.with_capacity field.Fq c) c (by omega) (by simp [alloc.vec.Vec.with_capacity]) gm gq gw as ⟨r, r1, r2, r3⟩
  exact ⟨r1.trans e, r2, fun i hi => r3 i (by omega)⟩

@[step] theorem rho_spec (omega : Slice field.Fp) (h : 12 ≤ omega.val.length) (g : ∀ a ∈ omega.val, FpOk a) :
    moved.rho omega ⦃ r => ∀ i : Fin 32,
      (r.val.getD i.val 0#u8).val = (Moulin.Proof.rhoOf (fun j : Fin 12 => valAt fpOf omega.val j) i).val ⦄ := by
  unfold moved.rho
  have hl : (rhoWords omega).length = 10 := by simp [rhoWords, rhoDigits]
  step with rho_outer_spec omega (by omega) g (Array.repeat 32#usize 0#u8) 10#usize (by simp)
    (by rw [List.drop_of_length_le (by simp [hl])]; simp [bytesN, rhoLoop]) as ⟨r, hr⟩
  rename_i i
  rw [← rhoLoop_eq_rhoOf, ← rhoWords, ← hr]
  simp [bytesN, List.getD_eq_getElem?_getD]

variable [X : MoulinMajority.Rust.Ext] in
@[step] theorem moved_weights_spec (rid : Array U8 64#usize) (omega : Slice field.Fp) (b : alloc.vec.Vec U8)
    (hlen : omega.val.length = 12) (hb : wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar omega = ok b) :
    moved.weights rid omega ⦃ r => r.val.length = 21 ∧ ∀ l < 21, ∀ i < 1280, weightAt r l i =
      ((Moulin.Engine.nth (tieRow rid b l) i).val : ℤ) - 128 ⦄ := by
  unfold moved.weights
  have hO : moved.OMEGA = 12#usize := by unfold moved.OMEGA; rfl
  have hC : moved.CHECKS = 21#usize := by unfold moved.CHECKS; rfl
  have hn : omega.len = 12#usize := by scalar_tac
  have h16 : UScalar.cast UScalarTy.U16 21#usize = 21#u16 := UScalar.eq_of_val_eq (by simp)
  simp only [hO, hC, if_pos hn, hb, lift, h16, bind_tc_ok]
  exact weights_outer_spec rid b _ (by simp [alloc.vec.Vec.with_capacity])

end Refine.MoulinMajorityFull
