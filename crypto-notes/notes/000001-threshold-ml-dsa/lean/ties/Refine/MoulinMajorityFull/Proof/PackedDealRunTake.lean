import Refine.MoulinMajorityFull.Proof.PackedDealRunBounds
import Refine.MoulinMajorityFull.Proof.PackedDealRunKept
import Refine.MoulinMajorityFull.Proof.PackedDealRunParts
import Refine.MoulinMajorityFull.Proof.PackedDealRunWords
open Common _root_.Rust Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

set_option maxHeartbeats 1000000 in
theorem take_core {x : link.Link} {H : Here G} {s : Stage} (hr : DealReady x H s) {d : packed.deal.PackedDeals}
    (hd : DealsIs d H.l.task) {made : packed.deal.Made} (hm : MadeIs made H.l.task H.l.party H.own) (sums : Slice U8)
    (y : Bool → Vals) (hs : bytes sums.val = (Byte.givenParts H.l.task H.l.party 2 y).flatten) (o : PartyState G) (hk : o.streams = H.own.streams)
    (hh : ∀ b n, n < max (count H.l.task b).1 (count H.l.task b).2 → o.received b H.l.party n = placed H.l.task H.l.party 2 (bytes sums.val) b n) :
    packed.deal.take_packed x d made sums ⦃ p =>
      Holds H.l.task true true (fun b n => (Packed.points H.l.task H.l.party o b n).1) (fun n => (Packed.points H.l.task H.l.party o true n).2)
        (covers H.l.task H.l.party o) p.plain p.kept p.kept_q p.covers ∧ LayoutIs p.layout H.l.task ⦄ := by
  obtain ⟨ok, f, hx, hl, hn, ht, hkk, hu, hr64, hw64⟩ := hr
  have hb := bounds ht
  have hdl := dealings_le ht
  have hnew : H.l.task.receivers = ∅ := Task.new_packed ht.packed
  have hnp : NewPoints H.l.task := fun k hk => by simp [Task.receiverList, hnew] at hk
  have hsm : Small H.l.task := f.small
  obtain ⟨hi, hpl, hseat⟩ := party_old ht hx
  unfold packed.deal.take_packed
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with link_party_spec ok hx hnp as ⟨seat, hseatv⟩
  step with pk_pairs_spec hx.group hsm .Old x.place false as ⟨from_s, hfs⟩
  step with sums_form_spec ht hd hi seat hseatv as ⟨form, hform⟩
  obtain ⟨f0, f1, f2, hfe, q0, q1, q2, hg0, hg1, hg2⟩ := sums_forms ht H.l.party hform
  have hfl : form.length = 3 := by simp [alloc.vec.Vec.length, hfe]
  have hsz := size_le_bound
  have hcn := counts_le ht
  have hpk := pkUsizeBig
  step as ⟨v0, hv0⟩
  have : v0 = f0 := by rw [hv0]; simp [hfe]
  subst this
  step with Bits.form_len_spec q0 (by have := hsz false _ hg0; omega) as ⟨first, hfirst⟩
  step as ⟨v0', hv0'⟩
  have : v0' = v0 := by rw [hv0']; simp [hfe]
  subst this
  step with Bits.form_len_spec q0 (by have := hsz false _ hg0; omega) as ⟨i0, hi0⟩
  step as ⟨v1, hv1⟩
  have : v1 = f1 := by rw [hv1]; simp [hfe]
  subst this
  step with Bits.form_len_spec q1 (by have := hsz false _ hg1; omega) as ⟨i1, hi1⟩
  have := hsz false _ hg0; have := hsz false _ hg1
  step as ⟨second, hsecond⟩
  have hs0 := hs
  rw [given_two] at hs
  have hvb : ∀ (l : List U8), (bytes l).length = l.length := fun l => by simp [bytes]
  have hvbt : ∀ (l : List U8) (k : ℕ), bytes (l.take k) = (bytes l).take k := fun l k => by simp [bytes, List.map_take]
  have hvbd : ∀ (l : List U8) (k : ℕ), bytes (l.drop k) = (bytes l).drop k := fun l k => by simp [bytes, List.map_drop]
  have hP0 := partOf_length H.l.task H.l.party y (false, false, (count H.l.task false).1)
  have hP1 := partOf_length H.l.task H.l.party y (true, false, (count H.l.task true).1)
  have hP2 := partOf_length H.l.task H.l.party y (true, true, (count H.l.task true).2)
  have hlen := congrArg List.length hs
  rw [hvb, List.length_append, List.length_append, hP0, hP1, hP2] at hlen
  simp only at hP0 hP1 hP2 hlen
  have hfirst' : first.val = Form.size [(false, (gotAt H.l.task H.l.party 2 (false, false, (count H.l.task false).1)).length)] := hfirst
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨first⟩ sums (by simp; omega) as ⟨s0, hs01, hs02⟩
  have hvs0 : bytes s0.val = partOf H.l.task H.l.party y (false, false, (count H.l.task false).1) := by
    rw [hs01, List.slice, List.drop_zero, hvbt, hs, List.append_assoc, List.take_left' (by rw [hP0]; exact hfirst'.symm)]
  step with Bits.read_values_spec fpLaws pk_fp_bits (by decide) (by decide) s0 (by rw [← hvb, hvs0, hP0]; have := hsz false _ hg0; omega)
    as ⟨ps, hps1, hps2⟩
  rw [hvs0, ← hvb, hvs0, partOf, show (44 : ℕ) = MoulinMajority.width false from rfl, read_part, wordsOf_cast_fst] at hps2
  have hi1' : i1.val = Form.size [(false, (gotAt H.l.task H.l.party 2 (true, false, (count H.l.task true).1)).length)] := hi1
  have hi0' : i0.val = Form.size [(false, (gotAt H.l.task H.l.party 2 (false, false, (count H.l.task false).1)).length)] := hi0
  have hfsec : first.val ≤ second.val := by omega
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨first, second⟩ sums (by show first ≤ second; exact hfsec)
    (by simp; omega) as ⟨s1, hs11, hs12⟩
  have hvs1 : bytes s1.val = partOf H.l.task H.l.party y (true, false, (count H.l.task true).1) := by
    rw [hs11, List.slice, hvbt, hvbd, hs, List.append_assoc, List.drop_left' (by rw [hP0]; exact hfirst'.symm),
      List.take_left' (by rw [hP1, hsecond, hfirst', hi0', hi1']; omega)]
  step with Bits.read_values_spec fpLaws pk_fp_bits (by decide) (by decide) s1 (by rw [← hvb, hvs1, hP1]; have := hsz false _ hg1; omega)
    as ⟨ks, hks1, hks2⟩
  rw [hvs1, ← hvb, hvs1, partOf, show (44 : ℕ) = MoulinMajority.width false from rfl, read_part, wordsOf_cast_fst] at hks2
  step as ⟨v2, hv2⟩
  have : v2 = f2 := by rw [hv2]; simp [hfe]
  subst this
  step with Bits.form_len_spec q2 (by have := hsz true _ hg2; omega) as ⟨i2, hi2⟩
  have := hsz true _ hg2
  step as ⟨i3, hi3⟩
  have hi2v : i2.val = Form.size [(true, (gotAt H.l.task H.l.party 2 (true, true, (count H.l.task true).2)).length)] := hi2
  have hsi : second.val ≤ i3.val := by omega
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨second, i3⟩ sums (by show second ≤ i3; exact hsi)
    (by simp; omega) as ⟨s2, hs21, hs22⟩
  have hvs2 : bytes s2.val = partOf H.l.task H.l.party y (true, true, (count H.l.task true).2) := by
    rw [hs21, List.slice, hvbt, hvbd, hs, List.drop_left' (by rw [List.length_append, hP0, hP1, hsecond, hi0', hi1']),
      List.take_of_length_le (by rw [hP2, hi3, hi2v]; omega)]
  step with Bits.read_values_spec fqLaws pk_fq_bits (by decide) (by decide) s2 (by rw [← hvb, hvs2, hP2]; omega)
    as ⟨qs, hqs1, hqs2⟩
  rw [hvs2, ← hvb, hvs2, partOf, show (23 : ℕ) = MoulinMajority.width true from rfl, read_part, wordsOf_cast_snd] at hqs2
  have hw0 := hb.1
  have hdsts : (alloc.vec.Vec.deref from_s).val = from_s.val := by simp [alloc.vec.Vec.deref]
  have hdw : ∀ (v : alloc.vec.Vec field.Fp), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have hdq : ∀ (v : alloc.vec.Vec field.Fq), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have hlts := from_len_le ht _ from_s.val hfs
  have hU0 := fun j (hj : j ∈ othersS H.l.task false H.l.party) => hu j (others_partner ht false hj) _ (List.mem_cons_self ..)
  have hU3 := fun j (hj : j ∈ othersS H.l.task false H.l.party) => hu j (others_partner ht false hj) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  step as ⟨nm0, hnm0⟩
  have hname0 : bytes nm0.val = text (if false then "kept" else "plain") := by rw [hnm0]; decide
  step with layout_dealings_spec hd.plain as ⟨D0, hD0⟩
  rw [dealingsN_pos hw0] at hD0
  step with rows_keys_fst ht f hx hl hn rfl hr64 false false false hkk.1 (.point false) (by simp) (by simp)
    (spells_toStr "point" (by decide +kernel)) nm0 hname0 (alloc.vec.Vec.deref from_s) (by rw [hdsts]; exact hfs) D0
    (by rw [hD0]; exact hdl.1) (by rw [hdsts, hD0]; have := Nat.mul_le_mul hdl.1 hlts; omega)
    (fun j hj => by rw [hD0]; exact (hU0 j hj).2) as ⟨w, hw1, hw2, hw3⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨v6, hv6⟩
  have : v6 = v0' := by rw [hv6]; simp [hfe]
  subst this
  have hgl : ∀ (b q : Bool) (c : ℕ), (gotAt H.l.task H.l.party 2 (b, q, c)).length ≤ c := fun b q c =>
    (List.length_filter_le _ _).trans (by simp)
  have hps_len : ps.val.length = (gotAt H.l.task H.l.party 2 (false, false, (count H.l.task false).1)).length := by
    have := congrArg List.length hps2; simpa using this
  step with alloc.vec.Vec.index_RangeTo_spec ps ⟨v6.count⟩ (by simp only [alloc.vec.Vec.length]; rw [hps_len, q0.1]) as ⟨s7, hs71, hs72⟩
  have hs7 : s7.val = ps.val := by
    rw [hs71, List.slice, List.drop_zero, Nat.sub_zero, show v6.count.val = ps.val.length by rw [q0.1, hps_len], List.take_length]
  obtain ⟨hdg0, hdg1⟩ := degrees_le ht
  have hmem0 : seat.val ∈ sPts H.l.task := by rw [hseatv]; exact List.mem_map_of_mem (by simp [holders, hi])
  have hc0 : 0 < (count H.l.task false).1 := by rw [count_plain]; omega
  have hoS : (othersS H.l.task false H.l.party).length = (sPts H.l.task).length - 1 := by
    rw [othersS_length false (by simp [holders, hi])]; simp [sPts]
  have hmp := congrArg List.length hm.plain
  simp only [wordsP, List.length_map, List.length_range] at hmp
  step with layout_points_spec hw64 fpLaws hd.plain (fits_of ht false hcn.1) (distinct_pts ht false (by norm_num [Moulin.P])) hdg0 seat
    (alloc.vec.Vec.deref made.plain) (alloc.vec.Vec.deref w) s7 (by rw [hdw]; exact hm.ok.1) (by rw [hdw]; exact hw2)
    (by rw [hs7]; exact hps1) (by rw [hdw, hmp]) (by rw [hdw, hw1, ← hoS, hD0, dealingsN_pos hw0])
    (by rw [hs7, hps_len, hseatv, got_len_sum ht false false _ (by simp [holders, hi]), dealingsN_pos hw0]; exact le_of_eq rfl) hw0 hc0
    as ⟨pl, pl1, pl2, pl3⟩
  have hhand : ∀ b n, n < max (count H.l.task b).1 (count H.l.task b).2 → o.received b H.l.party n =
      (if n ∈ gotAt H.l.task H.l.party 2 (b, false, (count H.l.task b).1) then (y b n).1 else 0,
       if b = true ∧ n ∈ gotAt H.l.task H.l.party 2 (true, true, (count H.l.task true).2) then (y b n).2 else 0) := by
    intro b n hn; rw [hh b n hn, hs0, Byte.placed_given]; simp [gives]
  have hplainW : wordsP pl = (List.range (count H.l.task false).1).map fun n => (Packed.points H.l.task H.l.party o false n).1 :=
    words_points_fst ht false hi o y pl.val (fun g => ((alloc.vec.Vec.deref made.plain).val.map fpLaws.val).getD g 0)
      (fun z => ((alloc.vec.Vec.deref w).val.map fpLaws.val).getD z 0) (fun k => (s7.val.map fpLaws.val).getD k 0) pl2
      (fun n hn => by have := pl3 n hn; rw [hseatv, dealingsN_pos hw0] at this; exact this)
      (fun n hn => by rw [hhand false n (lt_max_of_lt_left hn)])
      (fun _ k hk => by
        show (s7.val.map fpLaws.val).getD k 0 = _
        rw [hs7, hps2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl)
      (fun _ g hg => by rw [hdw]; exact made_own hk ht _ false hm.plain (by simp [holders, hi]) g hg)
      (fun _ k' hk' g hg => by
        rw [hdw, ← hD0]; show (w.val.map fpOf).getD _ 0 = _
        rw [hw3 k' hk' g (by rw [hD0]; exact hg)]; simp [arcOf, hk])
  step
  step with layout_receives_spec hd.kept seat as ⟨rb, hrb⟩
  have hWiff : H.l.party ∈ holders H.l.task true ↔ rb = true := by
    rw [hrb, hseatv, decide_eq_true_iff, show wPts H.l.task = (holders H.l.task true).map G.point from rfl, point_mem_iff ht true hi]
  have efw : (if rb = true then alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize core.clone.CloneUsize) from_s
      else Result.ok (alloc.vec.Vec.new (Array Usize 2#usize))) =
      Result.ok (if H.l.party ∈ holders H.l.task true then from_s else alloc.vec.Vec.new (Array Usize 2#usize)) := by
    by_cases hW : H.l.party ∈ holders H.l.task true
    · rw [if_pos (hWiff.1 hW), if_pos hW, pairs_clone]
    · rw [if_neg (fun h => hW (hWiff.2 h)), if_neg hW]
  rw [efw]; simp only [bind_tc_ok]
  step as ⟨nm1, hnm1⟩
  have hname1 : bytes nm1.val = text (if true then "kept" else "plain") := by rw [hnm1]; decide
  step with layout_dealings_spec hd.kept as ⟨D1, hD1⟩
  rw [dealingsN_pos hw0] at hD1
  have e1 : (Moulin.P == q) = false := by simp
  step with streams_guard fpLaws (.inl rfl) ht f hx hl hn rfl hr64 true (spells_toStr "point" (by decide +kernel)) nm1 hname1 from_s hfs D1
    (by rw [hD1]; exact hdl.2.1) (by rw [hD1]; have := Nat.mul_le_mul hdl.2.1 hlts; omega)
    (fun j hj => by rw [hD1, e1]; exact (hu j (others_partner ht false hj) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2)
    (H.l.party ∈ holders H.l.task true) as ⟨w1, hw12, hw13⟩
  step as ⟨v9, hv9⟩
  have : v9 = v1 := by rw [hv9]; simp [hfe]
  subst this
  have hks_len : ks.val.length = (gotAt H.l.task H.l.party 2 (true, false, (count H.l.task true).1)).length := by
    have := congrArg List.length hks2; simpa using this
  step with alloc.vec.Vec.index_RangeTo_spec ks ⟨v9.count⟩ (by simp only [alloc.vec.Vec.length]; rw [hks_len, q1.1]) as ⟨s12, hs121, hs122⟩
  have hs12 : s12.val = ks.val := by
    rw [hs121, List.slice, List.drop_zero, Nat.sub_zero, show v9.count.val = ks.val.length by rw [q1.1, hks_len], List.take_length]
  have hc1 : 0 < (count H.l.task true).1 := by rw [count_kept]; omega
  have hmk := congrArg List.length hm.kept
  simp only [wordsP, List.length_map, List.length_range] at hmk
  have hWp : seat.val ∈ wPts H.l.task ↔ H.l.party ∈ holders H.l.task true := by
    rw [hseatv, show wPts H.l.task = (holders H.l.task true).map G.point from rfl, point_mem_iff ht true hi]
  step with layout_points_guard hw64 fpLaws hd.kept (fits_of ht true hcn.2.1) (distinct_pts ht false (by norm_num [Moulin.P])) hdg1 seat
    (alloc.vec.Vec.deref made.kept) (alloc.vec.Vec.deref w1) s12 (by rw [hdw]; exact hm.ok.2.1) (by rw [hdw]; exact hw12)
    (by rw [hs12]; exact hks1) (fun _ => by rw [hdw, hmk])
    (fun hin => by rw [hdw, (hw13 (hWp.1 hin)).1, ← hoS, hD1, dealingsN_pos hw0])
    (fun hin => by rw [hs12, hks_len, hseatv, got_len_sum ht true false _ (hWp.1 hin), dealingsN_pos hw0]; exact le_of_eq rfl) hw0 hc1
    as ⟨kp, kp1, kp2, kp3⟩
  have hkeptW : wordsP kp = (List.range (count H.l.task true).1).map fun n => (Packed.points H.l.task H.l.party o true n).1 :=
    words_points_fst ht true hi o y kp.val (fun g => ((alloc.vec.Vec.deref made.kept).val.map fpLaws.val).getD g 0)
      (fun z => ((alloc.vec.Vec.deref w1).val.map fpLaws.val).getD z 0) (fun k => (s12.val.map fpLaws.val).getD k 0) kp2
      (fun n hn => by have := kp3 n hn; rw [hseatv, dealingsN_pos hw0] at this; exact this)
      (fun n hn => by rw [hhand true n (lt_max_of_lt_left hn)])
      (fun _ k hk => by
        show (s12.val.map fpLaws.val).getD k 0 = _
        rw [hs12, hks2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl)
      (fun hib g hg => by rw [hdw]; exact made_own hk ht _ true hm.kept hib g hg)
      (fun hib k' hk' g hg => by
        rw [hdw, ← hD1, (hw13 hib).2 k' hk' g (by rw [hD1]; exact hg), hk]
        have hp := others_partner ht false (List.getElem_mem hk')
        exact (keys_draw hkk.2 (.point true) (by simp) "point" (by simp) hp (lt_of_lt_of_le hg hdl.2.1)).2.2.1)
  step
  step as ⟨nm2, hnm2⟩
  have hname2 : bytes nm2.val = text (if true then "kept" else "plain") := by rw [hnm2]; decide
  step with layout_dealings_spec hd.kept_q as ⟨D2, hD2⟩
  rw [dealingsN_pos hw0] at hD2
  have e2 : (q == q) = true := by simp
  step with streams_guard fqLaws (.inr rfl) ht f hx hl hn rfl hr64 true (spells_toStr "point" (by decide +kernel)) nm2 hname2 from_s hfs D2
    (by rw [hD2]; exact hdl.2.2.1) (by rw [hD2]; have := Nat.mul_le_mul hdl.2.2.1 hlts; omega)
    (fun j hj => by rw [hD2, e2]; exact (hu j (others_partner ht false hj) _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2)
    (H.l.party ∈ holders H.l.task true) as ⟨w2, hw22, hw23⟩
  step as ⟨v12, hv12⟩
  have : v12 = v2 := by rw [hv12]; simp [hfe]
  subst this
  have hqs_len : qs.val.length = (gotAt H.l.task H.l.party 2 (true, true, (count H.l.task true).2)).length := by
    have := congrArg List.length hqs2; simpa using this
  step with alloc.vec.Vec.index_RangeTo_spec qs ⟨v12.count⟩ (by simp only [alloc.vec.Vec.length]; rw [hqs_len, q2.1]) as ⟨s17, hs171, hs172⟩
  have hs17 : s17.val = qs.val := by
    rw [hs171, List.slice, List.drop_zero, Nat.sub_zero, show v12.count.val = qs.val.length by rw [q2.1, hqs_len], List.take_length]
  have hc2 : 0 < (count H.l.task true).2 := by rw [count_kept_q]; omega
  have hmq := congrArg List.length hm.kept_q
  simp only [wordsQ, List.length_map, List.length_range] at hmq
  step with layout_points_guard hw64 fqLaws hd.kept_q (fits_of ht true hcn.2.2.1) (distinct_pts ht false (by norm_num [q])) hdg1 seat
    (alloc.vec.Vec.deref made.kept_q) (alloc.vec.Vec.deref w2) s17 (by rw [hdq]; exact hm.ok.2.2.1) (by rw [hdq]; exact hw22)
    (by rw [hs17]; exact hqs1) (fun _ => by rw [hdq, hmq])
    (fun hin => by rw [hdq, (hw23 (hWp.1 hin)).1, ← hoS, hD2, dealingsN_pos hw0])
    (fun hin => by rw [hs17, hqs_len, hseatv, got_len_sum ht true true _ (hWp.1 hin), dealingsN_pos hw0]; exact le_of_eq rfl) hw0 hc2
    as ⟨kq, kq1, kq2, kq3⟩
  have hkqW : wordsQ kq = (List.range (count H.l.task true).2).map fun n => (Packed.points H.l.task H.l.party o true n).2 :=
    words_points_snd ht true hi o y kq.val (fun g => ((alloc.vec.Vec.deref made.kept_q).val.map fqLaws.val).getD g 0)
      (fun z => ((alloc.vec.Vec.deref w2).val.map fqLaws.val).getD z 0) (fun k => (s17.val.map fqLaws.val).getD k 0) kq2
      (fun n hn => by have := kq3 n hn; rw [hseatv, dealingsN_pos hw0] at this; exact this)
      (fun n hn => by rw [hhand true n (lt_max_of_lt_right hn)]; simp)
      (fun _ k hk => by
        show (s17.val.map fqLaws.val).getD k 0 = _
        rw [hs17, hqs2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl)
      (fun hib g hg => by
        rw [hdq]; show (wordsQ made.kept_q).getD g 0 = _
        rw [hm.kept_q, dealingsN_pos hw0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg, poly_keys hk]
        simp [dealOwnAt, hib])
      (fun hib k' hk' g hg => by
        rw [hdq, ← hD2, (hw23 hib).2 k' hk' g (by rw [hD2]; exact hg), hk]
        have hp := others_partner ht false (List.getElem_mem hk')
        exact (keys_draw hkk.2 (.point true) (by simp) "point" (by simp) hp (lt_of_lt_of_le hg hdl.2.2.1)).2.2.2)
  step
  step as ⟨nm3, hnm3⟩
  have hname3 : bytes nm3.val = text (if false then "kept" else "plain") := by rw [hnm3]; decide
  step with layout_dealings_spec hd.covers as ⟨D3, hD3⟩
  have hcov : dealingsN (Packed.width H.l.task) (coverCount H.l.task) = coverDealings H.l.task := by
    rw [dealingsN, if_neg (by omega), coverings_eq _ hw0]; rfl
  rw [hcov] at hD3
  step with rows_keys_fst ht f hx hl hn rfl hr64 false false false hkk.1 (.deal false) (by simp) (by simp)
    (spells_toStr "deal" (by decide +kernel)) nm3 hname3 (alloc.vec.Vec.deref from_s) (by rw [hdsts]; exact hfs) D3
    (by rw [hD3]; exact hdl.2.2.2) (by rw [hdsts, hD3]; have := Nat.mul_le_mul hdl.2.2.2 hlts; omega)
    (fun j hj => by rw [hD3]; exact (hU3 j hj).2) as ⟨z, hz1, hz2, hz3⟩
  step as ⟨s22, hs22⟩
  have hs22v : s22.val = [] := by rw [hs22]; rfl
  obtain ⟨hcv0, hcc⟩ := coverCount_bounds ht
  have hmc := congrArg List.length hm.covers
  simp only [wordsP, List.length_map, List.length_range] at hmc
  have hopen : openD (sPts H.l.task) (#H.l.task.parties - 1) (dealingsN (Packed.width H.l.task) (coverCount H.l.task)) seat.val = [] := by
    have hl : (sPts H.l.task).length = #H.l.task.parties := by simp [sPts, seats_length]
    unfold openD; split
    all_goals first | rfl | (apply List.filter_eq_nil_iff.2; intro g _; rw [hl]; simp only [decide_eq_true_eq]; omega)
  step with layout_points_spec hw64 fpLaws hd.covers (fits_of ht false hcc) (distinct_pts ht false (by norm_num [Moulin.P]))
    (by have := hb.2.2.1; omega) seat (alloc.vec.Vec.deref made.covers) (alloc.vec.Vec.deref z) s22 (by rw [hdw]; exact hm.ok.2.2.2)
    (by rw [hdw]; exact hz2) (by rw [hs22v]; simp) (by rw [hdw, hmc, hcov])
    (by rw [hdw, hz1, ← hoS, hD3, hcov]) (by rw [hopen]; simp) hw0 hcv0 as ⟨cv, cv1, cv2, cv3⟩
  have hcovW : wordsP cv = (List.range (coverCount H.l.task)).map (covers H.l.task H.l.party o) :=
    words_covers ht hi o cv.val (fun g => ((alloc.vec.Vec.deref made.covers).val.map fpLaws.val).getD g 0)
      (fun z' => ((alloc.vec.Vec.deref z).val.map fpLaws.val).getD z' 0) cv2
      (fun n hn => by
        have := cv3 n hn
        rw [if_pos hmem0, hs22v, hcov, hseatv] at this
        simp only [List.map_nil, List.getD_nil, ite_self, add_zero] at this
        exact this)
      (fun g hg => by
        rw [hdw]; show (wordsP made.covers).getD g 0 = _
        rw [hm.covers, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg, cover_keys hk]; rfl)
      (fun k' hk' g hg => by
        rw [hdw, ← hD3]; show (z.val.map fpOf).getD _ 0 = _
        rw [hz3 k' hk' g (by rw [hD3]; exact hg)]; simp [arcOf, hk])
  step with program_layout_spec hd as ⟨lay, hlay⟩
  refine ⟨⟨fun _ => rfl, by rw [if_pos rfl]; exact hplainW, by rw [if_pos rfl]; exact hkeptW, by rw [if_pos rfl]; exact hkqW,
    by rw [if_pos rfl]; exact hcovW, ⟨pl1, kp1, kq1, cv1⟩⟩, hlay⟩
end Refine.MoulinMajorityFull.Packed
