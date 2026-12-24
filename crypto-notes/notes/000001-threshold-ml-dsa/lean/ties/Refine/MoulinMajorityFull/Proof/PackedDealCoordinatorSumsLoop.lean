import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsCall
import Moulin.Proof.Chain.GateInst
import MoulinMajority.Proof.Packed.LinkBPlaced
open Common _root_.Rust Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

def partyBytes (t : MoulinMajority.Task G) (B : Party G → Message G) (j : Party G) : Bytes :=
  (Byte.givenParts t j 2 fun e => outputs t fun i => heard t B i e j).flatten

omit X in
theorem partyBytes_eq (B : Party G → Message G) (j : Party G) : partyBytes t B j =
    Bits.wrote (MoulinMajority.width false) (Bits.wordsOf false (gotAt t j 2 (false, false, (count t false).1)).length
      (fun y => outputs t (fun i => heard t B i false j) ((gotAt t j 2 (false, false, (count t false).1)).getD y 0))) ++
    Bits.wrote (MoulinMajority.width false) (Bits.wordsOf false (gotAt t j 2 (true, false, (count t true).1)).length
      (fun y => outputs t (fun i => heard t B i true j) ((gotAt t j 2 (true, false, (count t true).1)).getD y 0))) ++
    Bits.wrote (MoulinMajority.width true) (Bits.wordsOf true (gotAt t j 2 (true, true, (count t true).2)).length
      (fun y => outputs t (fun i => heard t B i true j) ((gotAt t j 2 (true, true, (count t true).2)).getD y 0))) := by
  unfold partyBytes Byte.givenParts
  simp only [vectors_two, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Bits.pack_one]
  simp [List.append_assoc]

omit X in
theorem residues_lt_p (l : List U64) (hl : ∀ a ∈ l, FpOk a) : ∀ y ∈ Bits.residues fpLaws l, y < 2 ^ 44 := by
  intro y hy
  unfold Bits.residues at hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
  have := ZMod.val_lt (fpLaws.val a)
  have : Moulin.P < 2 ^ 44 := by norm_num [Moulin.P]
  omega
omit X in
theorem residues_lt_q (l : List U32) (hl : ∀ a ∈ l, FqOk a) : ∀ y ∈ Bits.residues fqLaws l, y < 2 ^ 23 := by
  intro y hy
  unfold Bits.residues at hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
  have := ZMod.val_lt (fqLaws.val a)
  have : Common.q < 2 ^ 23 := by norm_num [Common.q]
  omega

def PrivIs (t : MoulinMajority.Task G) (B : Party G → Message G) (part parts : ℕ) (s : ℕ) (priv : List (alloc.vec.Vec U8)) : Prop :=
  priv.length = s ∧ ∀ q (hq : q < t.partyList.length), q < s →
    (priv[q]?).map (fun v => bytes v.val) = some (if q % parts = part then partyBytes t B (t.partyList[q]) else [])

set_option maxHeartbeats 1000000 in
theorem sums_loop_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t)
    {B : Party G → Message G} {d : packed.deal.Decoded} (hd : DecodedIs d t (fun i => some (B i))) (part parts : Usize)
    (hp : part.val < parts.val) (it : core.ops.range.Range Usize) (he : it.end.val = t.partyList.length) (hs : it.start.val ≤ it.end.val)
    (priv : alloc.vec.Vec (alloc.vec.Vec U8)) (hpriv : PrivIs t B part.val parts.val it.start.val priv.val) :
    packed.deal.sums_part_loop it x.parties x.plain x.kept x.kept_q x.covers x.k x.width x.mixing x.tied x.cx x.signs x.attempts d
      part parts priv ⦃ r => r.1 = d ∧ PrivIs t B part.val parts.val t.partyList.length r.2.val ⦄ := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw64]
  have hsl : x.parties.val.length = t.partyList.length := by
    have := congrArg List.length hx.parties; simpa [sPts, holders, Task.partyList] using this
  unfold packed.deal.sums_part_loop
  refine loop.spec_decr_nat (fun y => t.partyList.length - y.1.start.val)
    (fun y => y.1.start.val ≤ t.partyList.length ∧ y.1.end = it.end ∧ PrivIs t B part.val parts.val y.1.start.val y.2.val)
    _ _ _ ?_ ⟨show it.start.val ≤ t.partyList.length by omega, rfl, hpriv⟩
  rintro ⟨it', pv⟩ ⟨a1, a2, a3⟩
  unfold packed.deal.sums_part_loop.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨y, it'', hy, hs', he'⟩
    subst hy
    simp only []
    have hle : it'.start.val < it.end.val := by rw [← a2]; exact hlt
    have hj : it'.start.val < t.partyList.length := by omega
    step as ⟨seat, hseat⟩
    have hseat' : seat.val = G.point (t.partyList[it'.start.val]) := by
      have e := congrArg (fun l => l[it'.start.val]?) hx.parties
      simp only [List.getElem?_map, sPts] at e
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa [holders, Task.partyList] using hj)] at e
      simp only [Option.map_some, Option.some.injEq] at e
      rw [hseat, e]; rfl
    step as ⟨i7, hi7⟩
    have hol : t.partyList.length ≤ 128 := by have := (bounds ht).2.2.1; simpa [Task.partyList] using this
    have hpl : pv.val.length < Usize.max := by rw [a3.1, hmax]; omega
    split
    · rename_i hne
      have hne' : ¬ (it'.start.val % parts.val = part.val) := by
        intro h; apply (bne_iff_ne).1 hne; apply UScalar.eq_of_val_eq; rw [hi7, h]
      step as ⟨pv', hpv'⟩
      refine ⟨by omega, by rw [he', a2], ⟨?_, ?_⟩, by omega⟩
      · rw [hpv', hs']; simp [a3.1]
      · intro q hq hq'
        rw [hpv']
        rw [hs'] at hq'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with h | h
        · rw [List.getElem?_append_left (by rw [a3.1]; exact h)]; exact a3.2 q hq h
        · subst h
          rw [List.getElem?_append_right (by rw [a3.1]), a3.1, Nat.sub_self]
          simp [hne', alloc.vec.Vec.new]
    · rename_i heq
      have heq' : it'.start.val % parts.val = part.val := by
        have h1 : i7.val = part.val := by simpa using heq
        rw [← hi7]; exact h1
      have hjo : t.partyList[it'.start.val] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hj)
      have hc := counts_le ht
      have hdr : ∀ {α : Type} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
      step with sums_form_spec ht hx hjo seat hseat' as ⟨form, hform⟩
      rw [pieceAt_two] at hform
      have hform' : List.Forall₂ VecIs form.val _ := hform
      obtain ⟨f0, fl1, h0, hfl1, hfv⟩ := List.forall₂_cons_right_iff.1 hform'
      obtain ⟨f1, fl2, h1, hfl2, rfl⟩ := List.forall₂_cons_right_iff.1 hfl1
      obtain ⟨f2, fl3, h2, hfl3, rfl⟩ := List.forall₂_cons_right_iff.1 hfl2
      rw [List.forall₂_nil_right_iff] at hfl3
      subst hfl3
      have hg0 := gotAt_two_le (t := t) (t.partyList[it'.start.val]) (false, false, (count t false).1)
      have hg1 := gotAt_two_le (t := t) (t.partyList[it'.start.val]) (true, false, (count t true).1)
      have hg2 := gotAt_two_le (t := t) (t.partyList[it'.start.val]) (true, true, (count t true).2)
      simp only at hg0 hg1 hg2
      have hfl3 : form.val.length = 3 := by rw [hfv]; rfl
      have hb0 : f0.bits.val = 44 := by rw [h0.2.1]; rfl
      have hb1 : f1.bits.val = 44 := by rw [h1.2.1]; rfl
      have hb2 : f2.bits.val = 23 := by rw [h2.2.1]; rfl
      have hnew : (alloc.vec.Vec.new U8).val = [] := rfl
      step as ⟨w0, hw0⟩
      have hw0' : w0 = f0 := by rw [hw0]; simp [hfv]
      subst hw0'
      step with coordinator_sums_pj ht B false hjo hx.plain hc.1 (alloc.vec.Vec.deref d.plain) (by rw [hdr]; exact hd.plain) (by rw [hdr]; exact hd.ok.1) seat hseat' as ⟨v2, hv2g, hv2⟩
      have hv2l : v2.val.length = (gotAt t (t.partyList[it'.start.val]) 2 (false, false, (count t false).1)).length := by
        have := congrArg List.length hv2; simpa using this
      have q1 : ∀ a ∈ (alloc.vec.Vec.deref v2).val, fpLaws.good a := by rw [hdr]; exact hv2g
      have q2 : w0.bits.val ≤ 64 := by rw [hb0]; omega
      have q3 : (alloc.vec.Vec.deref v2).val.length = w0.count.val := by rw [hdr, h0.1]; exact hv2l
      have q4 : ∀ y ∈ Bits.residues fpLaws (alloc.vec.Vec.deref v2).val, y < 2 ^ w0.bits.val := by rw [hb0, hdr]; exact residues_lt_p _ hv2g
      have q5 : w0.count.val * w0.bits.val ≤ Usize.max := by rw [h0.1, hb0, hmax]; omega
      have q6 : (alloc.vec.Vec.new U8).val.length + (w0.count.val * w0.bits.val + 7) / 8 ≤ Usize.max := by
        rw [h0.1, hb0, hmax, hnew]; simp only [List.length_nil]; omega
      have hws := Bits.vector_write_values_spec fpLaws w0 (alloc.vec.Vec.new U8) (alloc.vec.Vec.deref v2) q1 q2 q3 q4 q5 q6
      step with hws as ⟨out, hout⟩
      step as ⟨w1, hw1⟩
      have hw1' : w1 = f1 := by rw [hw1]; simp [hfv]
      subst hw1'
      step with coordinator_sums_pj ht B true hjo hx.kept hc.2.1 (alloc.vec.Vec.deref d.kept) (by rw [hdr]; exact hd.kept) (by rw [hdr]; exact hd.ok.2.1) seat hseat' as ⟨v4, hv4g, hv4⟩
      have hv4l : v4.val.length = (gotAt t (t.partyList[it'.start.val]) 2 (true, false, (count t true).1)).length := by
        have := congrArg List.length hv4; simpa using this
      have hol' : out.val.length ≤ 2 ^ 40 := by
        have := congrArg List.length hout; simp only [bytes_length, hnew, List.length_append, List.length_nil, zero_add] at this
        rw [this, Bits.wrote_length, Bits.residues_length, hdr, hv2l, hb0]; omega
      have r1 : ∀ a ∈ (alloc.vec.Vec.deref v4).val, fpLaws.good a := by rw [hdr]; exact hv4g
      have r2 : w1.bits.val ≤ 64 := by rw [hb1]; omega
      have r3 : (alloc.vec.Vec.deref v4).val.length = w1.count.val := by rw [hdr, h1.1]; exact hv4l
      have r4 : ∀ y ∈ Bits.residues fpLaws (alloc.vec.Vec.deref v4).val, y < 2 ^ w1.bits.val := by rw [hb1, hdr]; exact residues_lt_p _ hv4g
      have r5 : w1.count.val * w1.bits.val ≤ Usize.max := by rw [h1.1, hb1, hmax]; omega
      have r6 : out.val.length + (w1.count.val * w1.bits.val + 7) / 8 ≤ Usize.max := by rw [h1.1, hb1, hmax]; omega
      have hws1 := Bits.vector_write_values_spec fpLaws w1 out (alloc.vec.Vec.deref v4) r1 r2 r3 r4 r5 r6
      step with hws1 as ⟨out1, hout1⟩
      step as ⟨w2, hw2⟩
      have hw2' : w2 = f2 := by rw [hw2]; simp [hfv]
      subst hw2'
      step with coordinator_sums_qj ht B hjo hx.kept_q hc.2.2.1 (alloc.vec.Vec.deref d.kept_q) (by rw [hdr]; exact hd.kept_q) (by rw [hdr]; exact hd.ok.2.2.1) seat hseat' as ⟨v6, hv6g, hv6⟩
      have hv6l : v6.val.length = (gotAt t (t.partyList[it'.start.val]) 2 (true, true, (count t true).2)).length := by
        have := congrArg List.length hv6; simpa using this
      have hv4l' := hv4l
      have hol1 : out1.val.length ≤ 2 ^ 41 := by
        have := congrArg List.length hout1; simp only [bytes_length, List.length_append] at this
        rw [this, Bits.wrote_length, Bits.residues_length, hdr, hv4l, hb1]; omega
      have s1 : ∀ a ∈ (alloc.vec.Vec.deref v6).val, fqLaws.good a := by rw [hdr]; exact hv6g
      have s2 : w2.bits.val ≤ 64 := by rw [hb2]; omega
      have s3 : (alloc.vec.Vec.deref v6).val.length = w2.count.val := by rw [hdr, h2.1]; exact hv6l
      have s4 : ∀ y ∈ Bits.residues fqLaws (alloc.vec.Vec.deref v6).val, y < 2 ^ w2.bits.val := by rw [hb2, hdr]; exact residues_lt_q _ hv6g
      have s5 : w2.count.val * w2.bits.val ≤ Usize.max := by rw [h2.1, hb2, hmax]; omega
      have s6 : out1.val.length + (w2.count.val * w2.bits.val + 7) / 8 ≤ Usize.max := by rw [h2.1, hb2, hmax]; omega
      have hws2 := Bits.vector_write_values_spec fqLaws w2 out1 (alloc.vec.Vec.deref v6) s1 s2 s3 s4 s5 s6
      step with hws2 as ⟨out2, hout2⟩
      step as ⟨pv', hpv'⟩
      have hbytes : bytes out2.val = partyBytes t B (t.partyList[it'.start.val]) := by
        rw [hout2, hout1, hout, hnew, partyBytes_eq, hb0, hb1, hb2, hdr, hdr, hdr,
          res_words_p _ _ _ hv2, res_words_p _ _ _ hv4, res_words_q _ _ _ hv6]
        simp [MoulinMajority.width]
      refine ⟨by omega, by rw [he', a2], ⟨?_, ?_⟩, by omega⟩
      · rw [hpv', hs']; simp [a3.1]
      · intro q hq hq'
        rw [hpv']
        rw [hs'] at hq'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with h | h
        · rw [List.getElem?_append_left (by rw [a3.1]; exact h)]; exact a3.2 q hq h
        · subst h
          rw [List.getElem?_append_right (by rw [a3.1]), a3.1, Nat.sub_self]
          simp [heq', hbytes]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨y, it'', hy, hr'⟩
    subst hy
    simp only [spec_ok]
    refine ⟨trivial, ?_⟩
    have : ¬ it'.start.val < it.end.val := by rw [← a2]; exact hlt
    rwa [show it'.start.val = t.partyList.length by omega] at a3
end Refine.MoulinMajorityFull.Packed
