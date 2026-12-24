import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.PortFitSum
import Refine.MoulinMajorityFull.Proof.PortReshareCoin
import Refine.MoulinMajorityFull.Proof.ReshareLoops
import Refine.MoulinMajorityFull.Proof.ReshareMath
open Common _root_.Rust MoulinMajority MoulinMajority.ResharingField
open moulin_majority_full.field.Ext.Insts moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.link.received moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full Moulin.Proof
open Refine.MoulinMajorityFull.Check
open MoulinMajority.Byte
open moulin_majority_full.engine

theorem reshare_allM_same {T : Type} [DecidableEq T] (l : List (T × T)) {f : T × T → Result Bool}
    (h : ∀ x, f x = ok (decide (x.1 = x.2))) : List.allM f l = ok (decide (∀ x ∈ l, x.1 = x.2)) := by
  induction l with
  | nil => simp [List.allM, pure]
  | cons x l ih => rw [List.allM, h, bind_tc_ok]; by_cases e : x.1 = x.2 <;> simp [e, ih, pure]
theorem reshare_zip_same {T : Type} {a b : List T} (h : a.length = b.length) : (∀ x ∈ a.zip b, x.1 = x.2) ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp only [List.zip_cons_cons, List.forall_mem_cons, List.cons.injEq]; rw [ih (by simpa using h)]
theorem vec_u8_eq_ok (v w : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v w = ok (decide (v = w)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases l : v.length = w.length
  · rw [if_pos l, reshare_allM_same _ fun x => by simp]; simp only [reshare_zip_same l, alloc.vec.Vec.eq_iff]
  · rw [if_neg l, decide_eq_false (show ¬ v = w from fun e => l (congrArg _ e))]

theorem differ_p_spec {landed : Received} {k : Usize} {r : field.Lp} {ρ : KP × ResharingField.Kq} (hr : IsLp r ρ.1)
    {d : Slice field.Fp} {v : Vals} (hd : Check.Tab IsP d.val (2944 + 16) fun i => (v i).1) {zo zn : ℕ → Moulin.Fp} {oko okn : Prop}
    (ho : AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar IsP landed 0#usize .Old k 16 zo oko)
    (hn : AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar IsP landed 0#usize .New k 16 zn okn) :
    differ field.Fp.Insts.Moulin_majority_fullFieldScalar (Moulin_majority_fullFieldElement 16#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) landed k r d ⦃ b => ∃ x y, b.val = [x, y] ∧
      (x = true ↔ oko ∧ okn) ∧ (y = true ↔ ∀ i < 16, zo i - zn i = (ResharingField.fitSum (2944, 1280) ρ v i).1) ⦄ := by
  unfold differ
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok]
  unfold AtZero at ho hn
  step with ho as ⟨vo, bo, tvo, ebo⟩
  step with hn as ⟨vn, bn, tvn, ebn⟩
  have go : ∀ a ∈ (alloc.vec.Vec.deref vo).val, FpOk a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa [alloc.vec.Vec.deref] using ha); exact (tvo.2 i hi).1
  have gn : ∀ a ∈ (alloc.vec.Vec.deref vn).val, FpOk a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa [alloc.vec.Vec.deref] using ha); exact (tvn.2 i hi).1
  have dvo : (alloc.vec.Vec.deref vo).val = vo.val := by simp [alloc.vec.Vec.deref]
  have dvn : (alloc.vec.Vec.deref vn).val = vn.val := by simp [alloc.vec.Vec.deref]
  step with reshare_gap_spec fpLaws (alloc.vec.Vec.deref vo) (alloc.vec.Vec.deref vn) go gn as ⟨g, g1, g2, g3⟩
  have dg : (alloc.vec.Vec.deref g).val = g.val := by simp [alloc.vec.Vec.deref]
  rw [dvo, dvn] at g1 g3
  have lo := tvo.1
  have ln := tvn.1
  have tg : Check.Tab IsP (alloc.vec.Vec.deref g).val 16 (fun i => zo i - zn i) := by
    rw [dg]
    refine ⟨by rw [g1, lo, ln]; rfl, fun i hi => ?_⟩
    have hi' : i < 16 := by rw [g1, lo, ln] at hi; simpa using hi
    refine ⟨by simpa using g2 _ (List.getElem_mem hi), ?_⟩
    have e := g3 i (by rw [lo, ln]; simpa using hi')
    rw [valAt_getElem _ _ hi, valAt_getElem _ _ (by omega), valAt_getElem _ _ (by omega)] at e
    simp only [fpLaws_val] at e
    rw [e, (tvo.2 i (by omega)).2, (tvn.2 i (by omega)).2]
  step with write_p tg (by norm_num) as ⟨w1, hw1⟩
  step with fit_sum_lp lpElemLaws rfl (n := 0) (m := 2944) (m' := 1280) (v := v) hr (a := (Std.Array.empty U64).to_slice) (b := d)
    ⟨rfl, fun i h => by simp at h⟩ (by simpa using hd) as ⟨w2, hw2⟩
  rw [vec_u8_eq_ok]
  simp only [bind_tc_ok, spec_ok]
  refine ⟨_, _, rfl, by simp [ebo, ebn], ?_⟩
  have key : w1 = w2 ↔ bytes w1.val = bytes w2.val := by rw [bytes_inj]; exact ⟨fun h => h ▸ rfl, fun h => (alloc.vec.Vec.eq_iff ..).2 h⟩
  rw [decide_eq_true_iff, key, hw1, hw2, Nat.zero_add, pack4_eq_iff]
  simp [ofP]

theorem differ_q_spec {landed : Received} {k : Usize} {r : field.Lq} {ρ : KP × ResharingField.Kq} (hr : IsLq r ρ.2)
    {d : Slice field.Fq} {v : Vals} (hd : Check.Tab IsQ d.val (1280 + 32) fun i => (v i).2) {zo zn : ℕ → Fq} {oko okn : Prop}
    (ho : AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar IsQ landed 0#usize .Old k 32 zo oko)
    (hn : AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar IsQ landed 0#usize .New k 32 zn okn) :
    differ field.Fq.Insts.Moulin_majority_fullFieldScalar (Moulin_majority_fullFieldElement 32#usize 5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar) landed k r d ⦃ b => ∃ x y, b.val = [x, y] ∧
      (x = true ↔ oko ∧ okn) ∧ (y = true ↔ ∀ i < 32, zo i - zn i = (ResharingField.fitSum (2944, 1280) ρ v i).2) ⦄ := by
  unfold differ
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok]
  unfold AtZero at ho hn
  step with ho as ⟨vo, bo, tvo, ebo⟩
  step with hn as ⟨vn, bn, tvn, ebn⟩
  have go : ∀ a ∈ (alloc.vec.Vec.deref vo).val, FqOk a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa [alloc.vec.Vec.deref] using ha); exact (tvo.2 i hi).1
  have gn : ∀ a ∈ (alloc.vec.Vec.deref vn).val, FqOk a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa [alloc.vec.Vec.deref] using ha); exact (tvn.2 i hi).1
  have dvo : (alloc.vec.Vec.deref vo).val = vo.val := by simp [alloc.vec.Vec.deref]
  have dvn : (alloc.vec.Vec.deref vn).val = vn.val := by simp [alloc.vec.Vec.deref]
  step with reshare_gap_spec fqLaws (alloc.vec.Vec.deref vo) (alloc.vec.Vec.deref vn) go gn as ⟨g, g1, g2, g3⟩
  have dg : (alloc.vec.Vec.deref g).val = g.val := by simp [alloc.vec.Vec.deref]
  rw [dvo, dvn] at g1 g3
  have lo := tvo.1
  have ln := tvn.1
  have tg : Check.Tab IsQ (alloc.vec.Vec.deref g).val 32 (fun i => zo i - zn i) := by
    rw [dg]
    refine ⟨by rw [g1, lo, ln]; rfl, fun i hi => ?_⟩
    have hi' : i < 32 := by rw [g1, lo, ln] at hi; simpa using hi
    refine ⟨by simpa using g2 _ (List.getElem_mem hi), ?_⟩
    have e := g3 i (by rw [lo, ln]; simpa using hi')
    rw [valAt_getElem _ _ hi, valAt_getElem _ _ (by omega), valAt_getElem _ _ (by omega)] at e
    simp only [fqLaws_val] at e
    rw [e, (tvo.2 i (by omega)).2, (tvn.2 i (by omega)).2]
  step with write_q tg (by norm_num) as ⟨w1, hw1⟩
  step with fit_sum_lq lqElemLaws rfl (n := 0) (m := 1280) (m' := 2944) (v := v) hr (a := (Std.Array.empty U32).to_slice) (b := d)
    ⟨rfl, fun i h => by simp at h⟩ (by simpa using hd) as ⟨w2, hw2⟩
  rw [vec_u8_eq_ok]
  simp only [bind_tc_ok, spec_ok]
  refine ⟨_, _, rfl, by simp [ebo, ebn], ?_⟩
  have key : w1 = w2 ↔ bytes w1.val = bytes w2.val := by rw [bytes_inj]; exact ⟨fun h => h ▸ rfl, fun h => (alloc.vec.Vec.eq_iff ..).2 h⟩
  rw [decide_eq_true_iff, key, hw1, hw2, Nat.zero_add, pack8_eq_iff]
  simp [ofQ]

theorem opened_formed_spec (o : Opened) {ρ : KP × ResharingField.Kq} (h4 : IsLp o.r.1 ρ.1) (h8 : IsLq o.r.2 ρ.2)
    (held : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)) {v : Vals}
    (hp : Check.Tab IsP held.1.val (2944 + 16) fun k => (v k).1) (hq : Check.Tab IsQ held.2.val (1280 + 32) fun k => (v k).2) :
    Opened.formed o held ⦃ e => bytes e.val = MoulinMajority.pack [(false, 16), (true, 32)] (ResharingField.fitSum (2944, 1280) ρ v) ⦄ := by
  unfold Opened.formed
  rcases o with ⟨d, r4, r8⟩
  rcases held with ⟨s1, s2⟩
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift] at *
  have e0 : ((Std.Array.empty field.Fp).to_slice).val = [] := rfl
  have e2 : ((Std.Array.empty field.Fq).to_slice).val = [] := rfl
  step with fit_sum_lp lpElemLaws rfl (n := 0) (m := 2944) (m' := 1280) (v := v) h4 (a := (Std.Array.empty field.Fp).to_slice) (b := alloc.vec.Vec.deref s1)
    ⟨by simp [e0], fun i h => by simp [e0] at h⟩ (by simpa [alloc.vec.Vec.deref] using hp) as ⟨w, hw⟩
  step with reshare_secret_extend U8.Insts.ZeroizeDefaultIsZeroes (fun x => rfl) (alloc.vec.Vec.new U8) (alloc.vec.Vec.deref w)
    (by simp) as ⟨e1, he1⟩
  step with fit_sum_lq lqElemLaws rfl (n := 0) (m := 1280) (m' := 2944) (v := v) h8 (a := (Std.Array.empty field.Fq).to_slice) (b := alloc.vec.Vec.deref s2)
    ⟨by simp [e2], fun i h => by simp [e2] at h⟩ (by simpa [alloc.vec.Vec.deref] using hq) as ⟨w2, hw2⟩
  step with reshare_secret_extend U8.Insts.ZeroizeDefaultIsZeroes (fun x => rfl) e1 (alloc.vec.Vec.deref w2)
    (by
      have l1 := length_of_pack hw; have l2 := length_of_pack hw2
      rw [he1]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.new, Form.size, width] at l1 l2 ⊢; scalar_tac) as ⟨e3, he3⟩
  simp only [Nat.zero_add] at hw hw2
  rw [he3, he1, pack_pq, ← hw, ← hw2]
  simp [bytes, alloc.vec.Vec.deref, alloc.vec.Vec.new]

theorem opened_entry_spec (o : Opened) {ρ : KP × ResharingField.Kq} (h4 : IsLp o.r.1 ρ.1) (h8 : IsLq o.r.2 ρ.2)
    (held : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)) {v : Vals}
    (hp : Check.Tab IsP held.1.val (2944 + 16) fun k => (v k).1) (hq : Check.Tab IsQ held.2.val (1280 + 32) fun k => (v k).2) :
    Opened.entry o held ⦃ e => bytes e.val = MoulinMajority.pack [(false, 16), (true, 32)] (ResharingField.fitSum (2944, 1280) ρ v) ⦄ := by
  unfold Opened.entry
  refine spec_bind (opened_formed_spec o h4 h8 held hp hq) fun w hw => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, Std.uncurry_apply_pair]
  exact (spec_ok _).2 hw

end Refine.MoulinMajorityFull
