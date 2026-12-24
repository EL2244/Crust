import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.MovedBase
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

theorem Moved.new_loop_spec (sums : alloc.vec.Vec field.Fp) (dq : alloc.vec.Vec field.Fq) (b : Usize)
    (hb : b.val ≤ sums.val.length) (hl : b.val ≤ dq.val.length) (hs : ∀ a ∈ sums.val, FpOk a) (hz : ∀ a ∈ dq.val, FqOk a) :
    moved.Moved.new_loop ⟨0#usize, b⟩ sums dq ⦃ r => r.val.length = dq.val.length ∧ (∀ a ∈ r.val, FqOk a) ∧
      ∀ i < b.val, valAt fqOf r.val i = narrowQ (valAt fpOf sums.val i) ⦄ := by
  unfold moved.Moved.new_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fq) => s.val.length = dq.val.length ∧ (∀ a ∈ s.val, FqOk a) ∧
    ∀ i < k, valAt fqOf s.val i = narrowQ (valAt fpOf sums.val i)) _ _ _ _ (by simp) ⟨rfl, hz, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold moved.Moved.new_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hxg : FpOk x := hx ▸ hs _ (List.getElem_mem _)
    step with narrow_spec x hxg as ⟨f, hf1, hf2⟩
    step*
    have hi' : i.val < s.val.length := by omega
    refine ⟨s.set i f, by rw [index_mut_back_post], ?_, ?_, ?_⟩
    · simp [h1]
    · intro a ha
      simp only [alloc.vec.Vec.set_val_eq] at ha
      rcases List.mem_or_eq_of_mem_set ha with h | h
      · exact h2 a h
      · exact h ▸ hf1
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have hne : i.val ≠ j := by omega
        have : valAt fqOf (s.set i f).val j = valAt fqOf s.val j := by
          unfold valAt; simp [alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD, hne]
        rw [this]; exact h3 j hj
      · have : valAt fqOf (s.set i f).val i.val = fqOf f := by
          unfold valAt; simp [alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD, hi']
        rw [this, hf2, hx, valAt_getElem _ _ (by omega)]
  · intro it it' s e h
    unfold moved.Moved.new_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem Moved.shared_loop_spec (d : moved.Moved) (mq : Slice field.Fq) (share : alloc.vec.Vec field.Fq) (b : Usize)
    (hb : b.val ≤ mq.val.length ∧ b.val ≤ d.dq.val.length ∧ b.val ≤ d.dw.val.length) (hs : share.val.length = 0)
    (gm : ∀ a ∈ mq.val, FqOk a) (gq : ∀ a ∈ d.dq.val, FqOk a) (gw : ∀ a ∈ d.dw.val, FqOk a) :
    moved.Moved.shared_loop ⟨0#usize, b⟩ d.dq d.dw mq share ⦃ r => r.val.length = b.val ∧ (∀ a ∈ r.val, FqOk a) ∧
      ∀ i < b.val, valAt fqOf r.val i = valAt fqOf mq.val i + valAt fqOf d.dq.val i + valAt fqOf d.dw.val i ⦄ := by
  unfold moved.Moved.shared_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fq) => s.val.length = k ∧ (∀ a ∈ s.val, FqOk a) ∧
    ∀ i < k, valAt fqOf s.val i = valAt fqOf mq.val i + valAt fqOf d.dq.val i + valAt fqOf d.dw.val i) _ _ _ _
    (by simp) ⟨by simpa using hs, fun a ha => by simp [List.length_eq_zero_iff.1 hs] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold moved.Moved.shared_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with fq_add_spec x y (hx ▸ gm _ (List.getElem_mem _)) (hy ▸ gq _ (List.getElem_mem _)) as ⟨z, z1, z2⟩
    step as ⟨u, hu⟩
    step with fq_add_spec z u z1 (hu ▸ gw _ (List.getElem_mem _)) as ⟨t, t1, t2⟩
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with h | h
      · exact h2 a h
      · rw [List.mem_singleton.1 h]; exact t1
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, t2, z2, hx, hy, hu, valAt_getElem _ _ (by omega), valAt_getElem _ d.dq.val (by omega),
          valAt_getElem _ d.dw.val (by omega)]
  · intro it it' s e h
    unfold moved.Moved.shared_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem weightAt_getElem (w : alloc.vec.Vec (Array I16 1280#usize)) {l i : ℕ} (hl : l < w.val.length) (hi : i < 1280) :
    weightAt w l i = (w.val[l].val[i]'(by rw [w.val[l].property]; exact hi)).val := by
  simp [weightAt, List.getD_eq_getElem?_getD, hl, hi, w.val[l].property]

theorem rows_inner_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)
    (weights : alloc.vec.Vec (Array I16 1280#usize)) (small : alloc.vec.Vec F) (l : Usize)
    (hl : l.val < weights.val.length) (hs : small.val.length = 0) :
    moved.rows_loop0_loop0 I ⟨0#usize, 1280#usize⟩ weights small l ⦃ r => r.val.length = 1280 ∧ (∀ a ∈ r.val, L.good a) ∧
      ∀ i < 1280, valAt L.val r.val i = (weightAt weights l.val i : ZMod m) ⦄ := by
  unfold moved.rows_loop0_loop0
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec F) => s.val.length = k ∧ (∀ a ∈ s.val, L.good a) ∧
    ∀ i < k, valAt L.val s.val i = (weightAt weights l.val i : ZMod m)) _ _ _ _
    (by simp) ⟨by simpa using hs, fun a ha => by simp [List.length_eq_zero_iff.1 hs] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold moved.rows_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists (L.small (core.convert.num.FromI64I16.from x))
    simp only [et, bind_tc_ok]
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with h | h
      · exact h2 a h
      · rw [List.mem_singleton.1 h]; exact ht1
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, ht2, weightAt_getElem _ hl (by simpa using hi)]
        rw [core.convert.num.FromI64I16.from_val_eq, hx, ha]
  · intro it it' s e h
    unfold moved.rows_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem rows_outer_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)
    (weights : alloc.vec.Vec (Array I16 1280#usize)) (masks x : Slice F) (count : Usize)
    (hc : count.val ≤ weights.val.length ∧ count.val ≤ masks.val.length) (hx : x.val.length = 1280)
    (gx : ∀ a ∈ x.val, L.good a) (gm : ∀ a ∈ masks.val, L.good a) (rows small : alloc.vec.Vec F)
    (hr : rows.val.length = 0) :
    moved.rows_loop0 I ⟨0#usize, count⟩ weights masks x rows small ⦃ r => r.val.length = count.val ∧
      (∀ a ∈ r.val, L.good a) ∧ ∀ l < count.val, valAt L.val r.val l =
        ∑ i ∈ range 1280, (weightAt weights l i : ZMod m) * valAt L.val x.val i + valAt L.val masks.val l ⦄ := by
  unfold moved.rows_loop0
  refine Turns.span_loop _ (fun k (p : alloc.vec.Vec F × alloc.vec.Vec F) => p.1.val.length = k ∧
    (∀ a ∈ p.1.val, L.good a) ∧ ∀ l < k, valAt L.val p.1.val l =
      ∑ i ∈ range 1280, (weightAt weights l i : ZMod m) * valAt L.val x.val i + valAt L.val masks.val l) _ _ _ (rows, small)
    (by simp) ⟨by simpa using hr, fun a ha => by simp [List.length_eq_zero_iff.1 hr] at ha, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, sm⟩ hi e ⟨h1, h2, h3⟩
    unfold moved.rows_loop0.body
    simp only [e, bind_tc_ok, alloc.vec.Vec.truncate, show moved.BASE = 1280#usize by unfold moved.BASE; rfl]
    step with rows_inner_spec L weights (alloc.vec.Vec.from (sm.val.take (0#usize : Usize).val) (by simp)) i (by omega) (by simp)
      as ⟨sm1, s1, s2, s3⟩
    have hd : (alloc.vec.Vec.deref sm1).val = sm1.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists (L.dot (alloc.vec.Vec.deref sm1) x (by rw [hd]; exact s2) gx
      (by rw [hd, s1, hx]; norm_num))
    simp only [et, bind_tc_ok]
    step as ⟨t1, ht1'⟩
    obtain ⟨t2, et2, g2, v2⟩ := spec_imp_exists (L.add t t1 ht1 (ht1' ▸ gm _ (List.getElem_mem _)))
    simp only [et2, bind_tc_ok]
    step with svec_push_spec _ s t2 (by scalar_tac) as ⟨s', hs'⟩
    refine ⟨(s', sm1), rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · simp only [hs'] at ha
      rcases List.mem_append.1 ha with h | h
      · exact h2 a h
      · rw [List.mem_singleton.1 h]; exact g2
    · simp only [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by simp at h1; omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, v2, ht2, hd, ht1', ← valAt_getElem L.val masks.val (j := i.val) (by omega)]
        refine congrArg (· + valAt L.val masks.val i.val) ?_
        have hm : min sm1.val.length x.val.length = 1280 := by simp [s1, hx]
        unfold dotOf
        rewrite [hm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rewrite [← s3 k (Finset.mem_range.1 hk)]
        rfl
  · rintro it it' ⟨s, sm⟩ e h
    unfold moved.rows_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem fqOf_inj_iff {x y : U32} (hx : FqOk x) (hy : FqOk y) : fqOf x = fqOf y ↔ x = y :=
  ⟨fqOf_inj hx hy, fun h => h ▸ rfl⟩

def RowHolds (db y : List field.Fp) (yq mv hd : List field.Fq) (l : ℕ) : Prop :=
  narrowQ (valAt fpOf y l - valAt fpOf db l) - valAt fqOf mv l = valAt fqOf yq l + valAt fqOf hd l

theorem test_loop_spec (db : alloc.vec.Vec field.Fp) (y : Slice field.Fp) (yq : Slice field.Fq)
    (mv hd : alloc.vec.Vec field.Fq) (n : Usize) (hb : n.val ≤ db.val.length) (hy : n.val ≤ y.val.length)
    (hyq : n.val ≤ yq.val.length) (hm : n.val ≤ mv.val.length) (hh : n.val ≤ hd.val.length)
    (gb : ∀ a ∈ db.val, FpOk a) (gy : ∀ a ∈ y.val, FpOk a) (gyq : ∀ a ∈ yq.val, FqOk a) (gm : ∀ a ∈ mv.val, FqOk a)
    (gh : ∀ a ∈ hd.val, FqOk a) :
    moved.Moved.test_loop ⟨0#usize, n⟩ db y yq mv hd true ⦃ r =>
      (r = true ↔ ∀ l < n.val, RowHolds db.val y.val yq.val mv.val hd.val l) ⦄ := by
  unfold moved.Moved.test_loop
  refine Turns.span_loop _ (fun k (h : Bool) => (h = true ↔ ∀ l < k, RowHolds db.val y.val yq.val mv.val hd.val l)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' h hi e ih
    unfold moved.Moved.test_loop.body
    simp only [e, bind_tc_ok]
    split
    · next ht =>
      have gi (l : List field.Fp) (hl : i.val < l.length) (g : ∀ a ∈ l, FpOk a) : FpOk l[i.val] := g _ (List.getElem_mem _)
      have qi (l : List field.Fq) (hl : i.val < l.length) (g : ∀ a ∈ l, FqOk a) : FqOk l[i.val] := g _ (List.getElem_mem _)
      step as ⟨a, ha⟩
      step as ⟨b, hb'⟩
      step with fp_sub_spec a b (ha ▸ gi _ (by omega) gy) (hb' ▸ gi _ (by omega) gb) as ⟨c, c1, c2⟩
      step with narrow_spec c c1 as ⟨d, d1, d2⟩
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      step as ⟨u, hu⟩
      step with fq_sub_spec d u d1 (hu ▸ qi _ (by omega) gm) as ⟨v, v1, v2⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      step with fq_add_spec w z (hw ▸ qi _ (by omega) gyq) (hz ▸ qi _ (by omega) gh) as ⟨t, t1, t2⟩
      step with fq_eq v t as ⟨q, hq⟩
      refine ⟨q, rfl, ?_⟩
      rw [hq]
      have row : v = t ↔ RowHolds db.val y.val yq.val mv.val hd.val i.val := by
        rw [← fqOf_inj_iff v1 t1, v2, t2, d2, c2, hu, ha, hb', hw, hz]
        unfold RowHolds
        rw [valAt_getElem _ y.val (by omega), valAt_getElem _ db.val (by omega), valAt_getElem _ mv.val (by omega),
          valAt_getElem _ yq.val (by omega), valAt_getElem _ hd.val (by omega)]
      rw [row]
      have all := ih.1 ht
      constructor
      · intro hr l hl
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · exact all l hl
        · exact hr
      · intro hr; exact hr i.val (by omega)
    · next hf =>
      refine (spec_ok _).2 ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hf (ih.2 fun l hl => hall l (by omega))
  · intro it it' h e ih
    unfold moved.Moved.test_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨h, rfl, ih⟩

end Refine.MoulinMajorityFull
