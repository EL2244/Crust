import Refine.MoulinMajorityFull.Proof.DealRows
import Refine.MoulinMajorityFull.Proof.DealSendCode
open Common Rust Moulin MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem count_pos {t : MoulinMajority.Task G} (b : Bool) : 0 < (t.plan.count t b).1 ∧ 0 < (t.plan.count t b).2 := by
  cases t <;> cases b <;> simp [Plan.count]

omit X in
theorem per_pos {n w : ℕ} (hn : 0 < n) (hw : 0 < w) : 0 < ceilDiv n w := by
  unfold ceilDiv; exact Nat.div_pos (by omega) hw

omit X in
theorem deal_secret_extend {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (Check.extend_spec _ hc v s h) fun _ e => by simpa using e) fun _ e => e

set_option maxHeartbeats 1000000 in
theorem deal_send_code (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task) (hnp : NewPoints H.l.task)
    {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (hdealer : x.place.val < dealersEnd H.l.task)
    (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (hu : DealUnspent H b)
    (hc21 : ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧ ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21)
    (h64 : System.Platform.numBits = 64) :
    d.send x ⦃ r => ∃ RP : List (ZMod Moulin.P), ∃ RQ : List (ZMod q),
      let t := H.l.task; let p := x.place.val; let pl := placesOf t (dealSide t b)
      let sent := sentOf t b p pl.1 pl.2
      let e0 := if pl.1 ≤ p ∧ p < pl.2 then G.point H.l.party else 0
      let cP := ceilDiv (t.plan.count t b).1 t.width; let cQ := ceilDiv (t.plan.count t b).2 t.width
      RP.length = cP * (1 + sent.length) ∧ RQ.length = cQ * (1 + sent.length) ∧
      (∀ rr < 1 + sent.length, ∀ g < cP, RP.getD (cP * rr + g) 0 = rowVal Moulin.P H b p (seededOf t (dealSide t b) p) sent e0 rr g) ∧
      (∀ rr < 1 + sent.length, ∀ g < cQ, RQ.getD (cQ * rr + g) 0 = rowVal q H b p (seededOf t (dealSide t b) p) sent e0 rr g) ∧
      r.1.1.val.map fpLaws.val = rowOf cP 0 RP ∧ r.1.2.val.map fqLaws.val = rowOf cQ 0 RQ ∧
      (∀ a ∈ r.1.1.val, fpLaws.good a) ∧ (∀ a ∈ r.1.2.val, fqLaws.good a) ∧
      bytes r.2.val = (List.range' 1 sent.length).flatMap (fun k =>
           Bits.wrote 44 ((rowOf cP k RP).map ZMod.val) ++ Bits.wrote 23 ((rowOf cQ k RQ).map ZMod.val)) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have hw0 := width_pos ok ht
  have hcP := per_pos (count_pos (t := H.l.task) b).1 hw0
  have hcQ := per_pos (count_pos (t := H.l.task) b).2 hw0
  have hlen := allParties_length_le ok ht
  have hU : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, h64]
  have hq : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have dP : dealCount H.l.task b Moulin.P = (H.l.task.plan.count H.l.task b).1 := by simp [dealCount]
  have dQ : dealCount H.l.task b q = (H.l.task.plan.count H.l.task b).2 := by simp [dealCount, hq]
  unfold engine.deal.Deal.send
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_is_dealer_spec hx.group hs x.place as ⟨bd, hbd⟩
  rw [if_pos (by rw [hbd]; simpa using hdealer)]
  step with deal_rows_spec fpLaws (.inl rfl) ok f hx hl hn ht hs hnp hd hdealer hr64 hu
    (by rw [dP, hU]; have := Nat.mul_le_mul (hc21.1) (show (allParties H.l.task).length + 1 ≤ 257 by omega); omega)
    (by rw [dP]; exact hc21.1) as ⟨rows, hrg, hrl, hrv⟩
  step with deal_rows_spec fqLaws (.inr rfl) ok f hx hl hn ht hs hnp hd hdealer hr64 hu
    (by rw [dQ, hU]; have := Nat.mul_le_mul (hc21.2) (show (allParties H.l.task).length + 1 ≤ 257 by omega); omega)
    (by rw [dQ]; exact hc21.2) as ⟨rows_q, hqg, hql, hqv⟩
  step with deal_field_spec ok ht hx.group hs hd H.l.n false as ⟨fld, hfld⟩
  have hvecs : VecsAre fld.entry (dealForm H.l.task b) := by
    have := hfld.2.2; simp only at this; exact this.2.1
  obtain ⟨v0, v1, hent, h0, h1⟩ : ∃ v0 v1, fld.entry.val = [v0, v1] ∧
      VecIs v0 (false, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width) ∧
      VecIs v1 (true, ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width) := by
    unfold VecsAre dealForm at hvecs
    generalize he : fld.entry.val = l at hvecs
    rcases hvecs with _ | ⟨a0, r0⟩
    rcases r0 with _ | ⟨a1, r1⟩
    rcases r1 with _ | _
    exact ⟨_, _, rfl, a0, a1⟩
  step as ⟨form, hform⟩
  step as ⟨form_q, hformq⟩
  have ef : form = v0 := by rw [hform]; simp [hent]
  have efq : form_q = v1 := by rw [hformq]; simp [hent]
  subst ef efq
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  set n := (sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1 (placesOf H.l.task (dealSide H.l.task b)).2).length
    with hndef
  have hnl : n ≤ (allParties H.l.task).length := by
    have := placesOf_le_length H.l.task (dealSide H.l.task b)
    rw [hndef]; unfold sentOf; exact (List.length_filter_le _ _).trans (by simp; omega)
  have c0 : form.count.val = ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width := h0.1
  have b0 : form.bits.val = 44 := h0.2.1
  have c1 : form_q.count.val = ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width := h1.1
  have b1 : form_q.bits.val = 23 := h1.2.1
  rw [dP] at hrl hrv; rw [dQ] at hql hqv
  step as ⟨strings, hstr⟩
  have hs1 : strings.val = 1 + n := by
    rw [hstr]; show rows.val.length / form.count.val = 1 + n; rw [hrl, c0, Nat.mul_div_cancel_left _ hcP]
  have bP : form.count.val * (strings.val + 1) * 44 ≤ 2 ^ 21 * 258 * 44 :=
    Nat.mul_le_mul (Nat.mul_le_mul (c0 ▸ hc21.1) (by omega)) le_rfl
  have bQ : form_q.count.val * (strings.val + 1) * 23 ≤ 2 ^ 21 * 258 * 23 :=
    Nat.mul_le_mul (Nat.mul_le_mul (c1 ▸ hc21.2) (by omega)) le_rfl
  have bP1 : form.count.val * 44 ≤ 2 ^ 21 * 44 := Nat.mul_le_mul (c0 ▸ hc21.1) le_rfl
  have bQ1 : form_q.count.val * 23 ≤ 2 ^ 21 * 23 := Nat.mul_le_mul (c1 ▸ hc21.2) le_rfl
  have bS : strings.val * ((form.count.val * 44 + 7) / 8 + (form_q.count.val * 23 + 7) / 8) ≤
      258 * (2 ^ 21 * 44 + 2 ^ 21 * 23) :=
    Nat.mul_le_mul (by omega) (by omega)
  step with Bits.len_spec form (by rw [b0, hU]; omega) as ⟨i1, hi1⟩
  step with Bits.len_spec form_q (by rw [b1, hU]; omega) as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with send_loop_spec rows rows_q form.count form.bits form.modulus form_q (alloc.vec.Vec.with_capacity U8 i4) strings
    b0 b1 hrg hqg (by rw [hrl, c0, hs1]) (by rw [hql, c1, hs1]) (by omega)
    (by simp [alloc.vec.Vec.with_capacity]; rw [hU]; omega) ⟨by rw [hU]; omega, by rw [hU]; omega⟩ as ⟨fq1, out1, hfq, hout⟩
  subst hfq
  simp only [secret.Secret.new, bind_tc_ok]
  step as ⟨sP, hsP⟩
  step with deal_secret_extend field.Fp.Insts.ZeroizeDefaultIsZeroes (fun _ => rfl)
    (alloc.vec.Vec.with_capacity U64 form.count) sP (by simp [alloc.vec.Vec.with_capacity]) as ⟨own1, ho1⟩
  step as ⟨sQ, hsQ⟩
  step with deal_secret_extend field.Fq.Insts.ZeroizeDefaultIsZeroes (fun _ => rfl)
    (alloc.vec.Vec.with_capacity U32 fq1.count) sQ (by simp [alloc.vec.Vec.with_capacity]) as ⟨own2, ho2⟩
  have ew8 : (alloc.vec.Vec.with_capacity U8 i4).val = [] := by simp [alloc.vec.Vec.with_capacity]
  have ew64 : (alloc.vec.Vec.with_capacity U64 form.count).val = [] := by simp [alloc.vec.Vec.with_capacity]
  have ew32 : (alloc.vec.Vec.with_capacity U32 fq1.count).val = [] := by simp [alloc.vec.Vec.with_capacity]
  refine ⟨rows.val.map fpLaws.val, rows_q.val.map fqLaws.val, by rw [List.length_map, hrl], by rw [List.length_map, hql],
    hrv, hqv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho1, ew64, hsP, List.nil_append, ← c0]; unfold List.slice rowOf; rw [List.drop_zero, Nat.sub_zero, Nat.mul_zero, List.drop_zero,
      List.map_take]
  · rw [ho2, ew32, hsQ, List.nil_append, ← c1]; unfold List.slice rowOf; rw [List.drop_zero, Nat.sub_zero, Nat.mul_zero, List.drop_zero,
      List.map_take]
  · intro a ha; rw [ho1, ew64, hsP, List.nil_append] at ha; unfold List.slice at ha
    exact hrg a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  · intro a ha; rw [ho2, ew32, hsQ, List.nil_append] at ha; unfold List.slice at ha
    exact hqg a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  · rw [hout, ew8, hs1, Nat.add_sub_cancel_left]
    simp only [bytes, List.map_nil, List.nil_append]
    congr 1; funext k
    unfold Bits.residues rowOf
    rw [c0, c1]
    simp only [List.map_take, List.map_drop, List.map_map]
    rfl
end Refine.MoulinMajorityFull
