import Refine.MoulinMajorityFull.Proof.PackedDealRunBounds
import Refine.MoulinMajorityFull.Proof.PackedDealRunBytes
import Refine.MoulinMajorityFull.Proof.PackedDealRunPrep
import Refine.MoulinMajorityFull.Proof.PackedDealRunSlots
import Refine.MoulinMajorityFull.Proof.PackedDealRunTies
open Common _root_.Rust Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

set_option maxHeartbeats 1000000 in
theorem dealing_core {x : link.Link} {H : Here G} {s : Stage} (hr : DealReady x H s) {d : packed.deal.PackedDeals}
    (hd : DealsIs d H.l.task) :
    packed.deal.dealing x d ⦃ r => MadeIs r.1 H.l.task H.l.party H.own ∧
      bytes r.2.1.val = entryBytes H.l.task H.l.party (packBody H.l.task H.l.party H.own) ∧
      wordsP r.2.2 = (List.range (H.l.task.slots * coverDealings H.l.task)).map (fun e => tie H.l.task H.l.party H.own (e / H.l.task.slots) (e % H.l.task.slots)) ∧
      OkP r.2.2 ⦄ := by
  obtain ⟨ok, f, hx, hl, hn, ht, hk, hu, hr64, hw64⟩ := hr
  have hb := bounds ht
  have hdl := dealings_le ht
  have hnew : H.l.task.receivers = ∅ := Task.new_packed ht.packed
  have hnp : NewPoints H.l.task := fun k hk => by simp [Task.receiverList, hnew] at hk
  have hsm : Small H.l.task := f.small
  have hkk : d.k.val = H.l.task.slots := hd.k
  unfold packed.deal.dealing
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with link_party_spec ok hx hnp as ⟨seat, hseatv⟩
  step with deal_slot_points_spec d.k (by rw [hkk]; have := hb.2.2.2.2.1; omega) (by rw [hkk]; have := hb.2.2.2.2.2.1; omega)
    as ⟨slots, hsl1, hsl2⟩
  step with pk_pairs_spec hx.group hsm .Old x.place true as ⟨to_s, hts⟩
  step with pk_pairs_spec hx.group hsm .Signers x.place true as ⟨to_w, htw⟩
  obtain ⟨hi, hpl, hseat⟩ := party_old ht hx
  have hcn := counts_le ht
  have hw0 := hb.1
  have hdsts : (alloc.vec.Vec.deref to_s).val = to_s.val := by simp [alloc.vec.Vec.deref]
  have hdstw : (alloc.vec.Vec.deref to_w).val = to_w.val := by simp [alloc.vec.Vec.deref]
  have hlts := pairs_len_le ht .Old (.inl rfl) _ to_s.val hts
  have hltw := pairs_len_le ht .Signers (.inr rfl) _ to_w.val htw
  have hU0 := fun j (hj : j ∈ othersS H.l.task false H.l.party) => hu j (others_partner ht false hj) _ (List.mem_cons_self ..)
  have hU1 := fun j (hj : j ∈ othersS H.l.task true H.l.party) => hu j (others_partner ht true hj) _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hU2 := fun j (hj : j ∈ othersS H.l.task true H.l.party) => hu j (others_partner ht true hj) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hU3 := fun j (hj : j ∈ othersS H.l.task false H.l.party) => hu j (others_partner ht false hj) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  step as ⟨nm0, hnm0⟩
  have hname0 : bytes nm0.val = text (if false then "kept" else "plain") := by rw [hnm0]; decide
  step with layout_dealings_spec hd.plain as ⟨D0, hD0⟩
  rw [dealingsN_pos hw0] at hD0
  step with rows_keys_fst ht f hx hl hn rfl hr64 false false true hk.1 (.point false) (by simp) (by simp)
    (spells_toStr "point" (by decide +kernel)) nm0 hname0 (alloc.vec.Vec.deref to_s) (by rw [hdsts]; exact hts) D0
    (by rw [hD0]; exact hdl.1) (by rw [hdsts, hD0]; have := Nat.mul_le_mul hdl.1 hlts; scalar_tac)
    (fun j hj => by rw [hD0]; exact (hU0 j hj).1) as ⟨w, hw1, hw2, hw3⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hdw : ∀ (v : alloc.vec.Vec field.Fp), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  obtain ⟨hdg0, hdg1⟩ := degrees_le ht
  have hmem0 : seat.val ∈ sPts H.l.task := by rw [hseatv]; exact List.mem_map_of_mem (by simp [holders, hi])
  have hoth : ∀ b, (othersN ((holders H.l.task b).map G.point) seat.val).length = (othersS H.l.task b H.l.party).length := by
    intro b; rw [hseatv, othersN_point ht b hi, List.length_map]
  have hss0 : 0 < (sPts H.l.task).length := List.length_pos_of_mem hmem0
  have hss1 : 0 < (wPts H.l.task).length := by
    simp only [wPts, List.length_map, seats_length, if_true]; have := (seat_counts ht).2.2.2.2.2.1; omega
  step with layout_tell_spec hw64 fpLaws hd.plain (fits_of ht false hcn.1) (distinct_pts ht false (by norm_num [Moulin.P])) hdg0 seat
    (alloc.vec.Vec.deref w) (alloc.vec.Vec.deref slots) (by rw [hdw]; exact hw2) (by rw [hdw]; exact hsl1)
    (by rw [hdw, hw1, dealingsN_pos hw0, ← hD0]; exact le_of_eq (by rw [show sPts H.l.task = (holders H.l.task false).map G.point from rfl, hoth]))
    (by rw [hdw]; have := congrArg List.length hsl2; simp [slotPtsM] at this; rw [this, hkk]; have := hb.2.2.2.2.2.1; omega) hss0
    as ⟨pl, hpl⟩
  rw [if_pos hmem0] at hpl
  obtain ⟨pl1, pl2, pl3, pl4, pl5, pl6⟩ := hpl
  step
  step as ⟨nm1, hnm1⟩
  have hname1 : bytes nm1.val = text (if true then "kept" else "plain") := by rw [hnm1]; decide
  step with layout_dealings_spec hd.kept as ⟨D1, hD1⟩
  rw [dealingsN_pos hw0] at hD1
  step with rows_keys_fst ht f hx hl hn rfl hr64 true true true hk.2 (.point true) (by simp) (by simp)
    (spells_toStr "point" (by decide +kernel)) nm1 hname1 (alloc.vec.Vec.deref to_w) (by rw [hdstw]; exact htw) D1
    (by rw [hD1]; exact hdl.2.1) (by rw [hdstw, hD1]; have := Nat.mul_le_mul hdl.2.1 hltw; scalar_tac)
    (fun j hj => by rw [hD1]; exact (hU1 j hj).1) as ⟨w1, hw11, hw12, hw13⟩
  step as ⟨z1, hz1⟩
  have hz1v : z1.val.map fpOf = [0] ∧ ∀ y ∈ z1.val, FpOk y := by
    rw [hz1]; constructor <;> simp [Array.to_slice, FpOk, fpOf, field.Fp.ZERO]
  step with layout_tell_spec hw64 fpLaws hd.kept (fits_of ht true hcn.2.1) (distinct_pts ht false (by norm_num [Moulin.P])) hdg1 seat
    (alloc.vec.Vec.deref w1) z1 (by rw [hdw]; exact hw12) hz1v.2
    (by rw [hdw, hw11, dealingsN_pos hw0, ← hD1]; exact le_of_eq (by rw [show wPts H.l.task = (holders H.l.task true).map G.point from rfl, hoth]))
    (by have := congrArg List.length hz1v.1; simp at this; omega) hss1
    as ⟨kp, hkp⟩
  rw [if_pos hmem0] at hkp
  obtain ⟨kp1, kp2, kp3, kp4, kp5, kp6⟩ := hkp
  step
  step as ⟨nm2, hnm2⟩
  have hname2 : bytes nm2.val = text (if true then "kept" else "plain") := by rw [hnm2]; decide
  step with layout_dealings_spec hd.kept_q as ⟨D2, hD2⟩
  rw [dealingsN_pos hw0] at hD2
  step with rows_keys_snd ht f hx hl hn rfl hr64 true true true hk.2 (.point true) (by simp) (by simp)
    (spells_toStr "point" (by decide +kernel)) nm2 hname2 (alloc.vec.Vec.deref to_w) (by rw [hdstw]; exact htw) D2
    (by rw [hD2]; exact hdl.2.2.1) (by rw [hdstw, hD2]; have := Nat.mul_le_mul hdl.2.2.1 hltw; scalar_tac)
    (fun j hj => by rw [hD2]; exact (hU2 j hj).1) as ⟨w2, hw21, hw22, hw23⟩
  step as ⟨z2, hz2⟩
  have hz2v : z2.val = [] := by rw [hz2]; simp [Array.to_slice, Std.Array.empty]
  have hdq : ∀ (v : alloc.vec.Vec field.Fq), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  step with layout_tell_spec hw64 fqLaws hd.kept_q (fits_of ht true hcn.2.2.1) (distinct_pts ht false (by norm_num [q])) hdg1 seat
    (alloc.vec.Vec.deref w2) z2 (by rw [hdq]; exact hw22) (by rw [hz2v]; simp)
    (by rw [hdq, hw21, dealingsN_pos hw0, ← hD2]; exact le_of_eq (by rw [show wPts H.l.task = (holders H.l.task true).map G.point from rfl, hoth]))
    (by rw [hz2v]; simp) hss1
    as ⟨kq, hkq⟩
  rw [if_pos hmem0] at hkq
  obtain ⟨kq1, kq2, kq3, kq4, kq5, kq6⟩ := hkq
  step
  rw [dealingsN_pos hw0] at pl4 pl5 pl6 kp4 kp5 kp6 kq4 kq5 kq6
  have hzp : ∀ k (hk : k < (othersS H.l.task false H.l.party).length), ∀ g < ceilDiv (count H.l.task false).1 (Packed.width H.l.task),
      (w.val.map fpLaws.val).getD (ceilDiv (count H.l.task false).1 (Packed.width H.l.task) * k + g) 0 =
        (nth ((H.own.streams ((othersS H.l.task false H.l.party)[k])).1 (.point false)) g).1 := by
    intro k hk g hg; rw [← hD0]; exact hw3 k hk g (by rw [hD0]; exact hg)
  have hzk : ∀ k (hk : k < (othersS H.l.task true H.l.party).length), ∀ g < ceilDiv (count H.l.task true).1 (Packed.width H.l.task),
      (w1.val.map fpLaws.val).getD (ceilDiv (count H.l.task true).1 (Packed.width H.l.task) * k + g) 0 =
        (nth ((H.own.streams ((othersS H.l.task true H.l.party)[k])).1 (.point true)) g).1 := by
    intro k hk g hg; rw [← hD1]; exact hw13 k hk g (by rw [hD1]; exact hg)
  have hpD : mixing H.l.task ≤ ceilDiv (count H.l.task false).1 (Packed.width H.l.task) := by
    rw [count_plain, show Packed.width H.l.task * mixing H.l.task + (22 * polysPerVector H.l.task + 764 * attemptGroups H.l.task) + (3 * polysPerVector H.l.task + 1929 * attemptGroups H.l.task) + 24 =
      Packed.width H.l.task * mixing H.l.task + (22 * polysPerVector H.l.task + 764 * attemptGroups H.l.task + (3 * polysPerVector H.l.task + 1929 * attemptGroups H.l.task) + 24) by ring,
      per_mul_add hw0]; omega
  have hkD : H.l.task.slots * tied H.l.task ≤ ceilDiv (count H.l.task true).1 (Packed.width H.l.task) := by
    rw [count_kept, per_mul_add hw0]; omega
  have hsll : slots.val.length = H.l.task.slots := by have := congrArg List.length hsl2; simp [slotPtsM] at this; rw [this, hkk]
  simp only [hdw] at pl6 kp6 pl4 kp4 kq4 pl5 kp5 kq5
  simp only [hdq] at kq4 kq5 kq6
  have hP : ∀ g < mixing H.l.task, ∀ s < H.l.task.slots, fpAt (alloc.vec.Vec.deref pl.at).val (H.l.task.slots * g + s) =
      (Packed.poly H.l.task H.l.party H.own false (slotAt s) g).1 := by
    intro g hg s hs
    have hgD := lt_of_lt_of_le hg hpD
    have hL : (slots.val.map fpLaws.val).length = H.l.task.slots := by simp [hsll]
    show ((alloc.vec.Vec.deref pl.at).val.map fpLaws.val).getD _ 0 = _
    rw [hdw, pl6, ← hL, flatMap_blocks_getD _ _ _ _ g s hgD (by rw [hL]; exact hs)]
    have hsv : (slots.val.map fpLaws.val)[s]'(by rw [hL]; exact hs) = ((slotAt s : ℕ) : ZMod Moulin.P) := by
      have e := congrArg (·[s]?) hsl2
      simp only [List.getElem?_map, slotPtsM, List.getElem?_range, hkk, hs, Option.map_some] at e
      rw [← Option.some_inj, ← List.getElem?_eq_getElem]; simpa using e
    rw [hsv, hseatv]
    exact tell_poly_fst ht false hi H.own _ _ hzp hgD (slotAt s)
  have hK : ∀ n < H.l.task.slots * tied H.l.task, fpAt (alloc.vec.Vec.deref kp.at).val n = (Packed.poly H.l.task H.l.party H.own true 0 n).1 := by
    intro n hn
    have hnD := lt_of_lt_of_le hn hkD
    have hL : (z1.val.map fpLaws.val).length = 1 := by have := congrArg List.length hz1v.1; simpa using this
    show ((alloc.vec.Vec.deref kp.at).val.map fpLaws.val).getD _ 0 = _
    rw [hdw, kp6, show n = (z1.val.map fpLaws.val).length * n + 0 by rw [hL]; omega,
      flatMap_blocks_getD _ _ _ _ n 0 hnD (by rw [hL]; omega)]
    have hz0 : (z1.val.map fpLaws.val)[0]'(by rw [hL]; omega) = ((0 : ℕ) : ZMod Moulin.P) := by
      have e := congrArg (·[0]?) hz1v.1
      rw [← Option.some_inj, ← List.getElem?_eq_getElem]; simpa using e
    rw [hz0, hseatv, show (z1.val.map fpLaws.val).length * n + 0 = n by rw [hL]; omega]
    exact tell_poly_fst ht true hi H.own _ _ hzk hnD 0
  have hpll : H.l.task.slots * mixing H.l.task ≤ (alloc.vec.Vec.deref pl.at).val.length := by
    have := congrArg List.length pl6
    rw [List.length_map, flatMap_blocks_length, List.length_map, hsll] at this
    rw [hdw, this]; exact Nat.mul_le_mul_left _ hpD
  have hkzl : H.l.task.slots * tied H.l.task ≤ (alloc.vec.Vec.deref kp.at).val.length := by
    have := congrArg List.length kp6
    have hz1l : z1.val.length = 1 := by have := congrArg List.length hz1v.1; simpa using this
    rw [List.length_map, flatMap_blocks_length, List.length_map, hz1l, Nat.one_mul] at this
    rw [hdw, this]; exact hkD
  step with ties_spec ht hd H.l.party H.own (alloc.vec.Vec.deref pl.at) (alloc.vec.Vec.deref kp.at) hpll hkzl
    (by rw [hdw]; exact pl3) (by rw [hdw]; exact kp3) hP hK as ⟨ties, ht1, ht2, ht3⟩
  step as ⟨nm3, hnm3⟩
  have hname3 : bytes nm3.val = text (if false then "kept" else "plain") := by rw [hnm3]; decide
  step with layout_dealings_spec hd.covers as ⟨D3, hD3⟩
  have hcov : dealingsN (Packed.width H.l.task) (coverCount H.l.task) = coverDealings H.l.task := by
    rw [dealingsN, if_neg (by omega), coverings_eq _ hw0]; rfl
  rw [hcov] at hD3
  step with rows_keys_fst ht f hx hl hn rfl hr64 false false true hk.1 (.deal false) (by simp) (by simp)
    (spells_toStr "deal" (by decide +kernel)) nm3 hname3 (alloc.vec.Vec.deref to_s) (by rw [hdsts]; exact hts) D3
    (by rw [hD3]; exact hdl.2.2.2) (by rw [hdsts, hD3]; have := Nat.mul_le_mul hdl.2.2.2 hlts; scalar_tac)
    (fun j hj => by rw [hD3]; exact (hU3 j hj).1) as ⟨zc, hzc1, hzc2, hzc3⟩
  have hdsv : (alloc.vec.Vec.deref d.parties).val.map (·.val) = sPts H.l.task := by
    have := hd.parties; simpa [alloc.vec.Vec.deref] using this
  have hdsl : (alloc.vec.Vec.deref d.parties).val.length = (holders H.l.task false).length := by
    have := congrArg List.length hdsv; simpa [sPts] using this
  have htl : (alloc.vec.Vec.deref ties).val.length = H.l.task.slots * coverDealings H.l.task := by rw [hdw]; exact ht1
  have hsl' : (alloc.vec.Vec.deref slots).val.length = H.l.task.slots := by rw [hdw]; exact hsll
  have hDc : (alloc.vec.Vec.deref ties).val.length / (alloc.vec.Vec.deref slots).val.length = coverDealings H.l.task := by
    rw [htl, hsl', Nat.mul_div_cancel_left _ (by have := hb.2.2.2.2.1; omega)]
  have hothl : (othersS H.l.task false H.l.party).length = (holders H.l.task false).length - 1 :=
    othersS_length false (by simp [holders, hi])
  step with cover_spec fpLaws (alloc.vec.Vec.deref d.parties) (by rw [hdsv]; exact pts_nodup ht false) seat
    (alloc.vec.Vec.deref zc) (alloc.vec.Vec.deref ties) (alloc.vec.Vec.deref slots) (by rw [hdw]; exact hzc2)
    (by rw [hdw]; exact ht2) (by rw [hdw]; exact hsl1) (by rw [hdsl, seats_length]; have := hb.2.2.1; simp; omega)
    (by rw [hdsl, hDc, hdw, hzc1, hD3, hothl, Nat.mul_comm]) as ⟨cv, hcv1, hcv2, hcv3⟩
  have hk0 : (alloc.vec.Vec.deref slots).val.length ≠ 0 := by rw [hsl']; have := hb.2.2.2.2.1; omega
  have hmemd : seat.val ∈ (alloc.vec.Vec.deref d.parties).val.map (·.val) := by rw [hdsv]; exact hmem0
  rw [if_pos ⟨hmemd, hk0⟩] at hcv3
  obtain ⟨co, ctold⟩ := hcv3
  rw [hdsv, hDc, hsl', hseatv] at co ctold
  have hCI : CoverIn H.l.task H.l.party H.own (coverDealings H.l.task) ((alloc.vec.Vec.deref zc).val.map fpLaws.val)
      ((alloc.vec.Vec.deref ties).val.map fpLaws.val) ((alloc.vec.Vec.deref slots).val.map fpLaws.val) := by
    rw [hdw, hdw, hdw]
    exact cover_in ht hi H.own zc ties slots (by rw [hzc1, hD3]) (fun k hk g hg => by rw [← hD3]; exact hzc3 k hk g (by rw [hD3]; exact hg))
      ht3 (by rw [hsl2, hkk])
  step
  step with entries_form_spec ht hd hi seat hseatv as ⟨form, hform⟩
  have hties := ties_words (i := H.l.party) (o := H.own) ties (by have := hb.2.2.2.2.1; omega) ht1 ht3
  have hzq : ∀ k (hk : k < (othersS H.l.task true H.l.party).length), ∀ g < ceilDiv (count H.l.task true).2 (Packed.width H.l.task),
      (w2.val.map fqLaws.val).getD (ceilDiv (count H.l.task true).2 (Packed.width H.l.task) * k + g) 0 =
        (nth ((H.own.streams ((othersS H.l.task true H.l.party)[k])).1 (.point true)) g).2 := by
    intro k hk g hg; rw [← hD2]; exact hw23 k hk g (by rw [hD2]; exact hg)
  rw [hseatv] at pl4 kp4 kq4
  have hmade : MadeIs { plain := pl.own, kept := kp.own, kept_q := kq.own, covers := cv.own } H.l.task H.l.party H.own :=
    ⟨own_poly_fst ht false hi H.own pl.own _ hzp pl4, own_poly_fst ht true hi H.own kp.own _ hzk kp4,
      own_poly_snd ht true hi H.own kq.own _ hzq kq4,
      by show cv.own.val.map fpLaws.val = _; rw [co]; exact List.map_congr_left fun g hg => ownL_game H.own ht hi hCI (List.mem_range.1 hg),
      ⟨pl1, kp1, kq1, hcv1⟩⟩
  rw [VecsAre, packing_two_forms] at hform
  obtain ⟨f0, f1, f2, f3, hfe, q0, q1, q2, q3⟩ : ∃ f0 f1 f2 f3, form.val = [f0, f1, f2, f3] ∧
      VecIs f0 (false, (MoulinMajority.toldAt H.l.task H.l.party (false, false, (count H.l.task false).1)).length) ∧
      VecIs f1 (false, (MoulinMajority.toldAt H.l.task H.l.party (true, false, (count H.l.task true).1)).length) ∧
      VecIs f2 (true, (MoulinMajority.toldAt H.l.task H.l.party (true, true, (count H.l.task true).2)).length) ∧
      VecIs f3 (false, (H.l.task.slots - 1) * coverDealings H.l.task) := by
    generalize form.val = L at hform ⊢
    rcases hform with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, hnil⟩⟩⟩⟩
    cases hnil
    exact ⟨_, _, _, _, rfl, a0, a1, a2, a3⟩
  have he0 : pl.entries.val.map fpOf = (MoulinMajority.toldAt H.l.task H.l.party (false, false, (count H.l.task false).1)).map
      fun y => (entry H.l.task H.l.party H.own false y.1 y.2).1 := by
    show pl.entries.val.map fpLaws.val = _; rw [pl5, hseatv]; exact entries_fst ht false hi H.own _ hzp
  have he1 : kp.entries.val.map fpOf = (MoulinMajority.toldAt H.l.task H.l.party (true, false, (count H.l.task true).1)).map
      fun y => (entry H.l.task H.l.party H.own true y.1 y.2).1 := by
    show kp.entries.val.map fpLaws.val = _; rw [kp5, hseatv]; exact entries_fst ht true hi H.own _ hzk
  have he2 : kq.entries.val.map fqOf = (MoulinMajority.toldAt H.l.task H.l.party (true, true, (count H.l.task true).2)).map
      fun y => (entry H.l.task H.l.party H.own true y.1 y.2).2 := by
    show kq.entries.val.map fqLaws.val = _; rw [kq5, hseatv]; exact entries_snd ht true hi H.own _ hzq
  have he3 : cv.told.val.map fpOf = (List.range ((H.l.task.slots - 1) * coverDealings H.l.task)).map
      fun n => (toldCovers H.l.task H.l.party H.own n).1 := by
    show cv.told.val.map fpLaws.val = _; rw [ctold]
    exact List.map_congr_left fun n hn => toldCL_game H.own ht hi hCI rfl (List.mem_range.1 hn)
  have hdf : (alloc.vec.Vec.deref form).val = [f0, f1, f2, f3] := by rw [← hfe]; simp [alloc.vec.Vec.deref]
  have hfit := entry_forms_fit ht H.l.party q0 q1 q2 q3
  step with Bits.wire_len_spec (alloc.vec.Vec.deref form) (fun v hv => by
      rw [hdf] at hv; have := Nat.mul_le_mul (hfit v hv).1 (hfit v hv).2; scalar_tac)
    (by rw [hdf]; simp only [Bits.lenAll, Bits.lenOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have p0 := Nat.mul_le_mul (hfit f0 (by simp)).1 (hfit f0 (by simp)).2
        have p1 := Nat.mul_le_mul (hfit f1 (by simp)).1 (hfit f1 (by simp)).2
        have p2 := Nat.mul_le_mul (hfit f2 (by simp)).1 (hfit f2 (by simp)).2
        have p3 := Nat.mul_le_mul (hfit f3 (by simp)).1 (hfit f3 (by simp)).2
        have := pkUsizeBig; omega) as ⟨i4, hi4⟩
  have hl0 : pl.entries.val.length = f0.count.val := by rw [q0.1, ← List.length_map (f := fpOf), he0, List.length_map]
  have hl1 : kp.entries.val.length = f1.count.val := by rw [q1.1, ← List.length_map (f := fpOf), he1, List.length_map]
  have hl2 : kq.entries.val.length = f2.count.val := by rw [q2.1, ← List.length_map (f := fqOf), he2, List.length_map]
  have hl3 : cv.told.val.length = f3.count.val := by rw [q3.1, ← List.length_map (f := fpOf), he3, List.length_map, List.length_range]
  have hdv : ∀ (v : alloc.vec.Vec field.Fp), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have hdvq : ∀ (v : alloc.vec.Vec field.Fq), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  have b0 := (hfit f0 (by simp)).1; have b1 := (hfit f1 (by simp)).1; have b2 := (hfit f2 (by simp)).1; have b3 := (hfit f3 (by simp)).1
  have w0 : f0.bits.val = 44 := by rw [q0.2.1]; rfl
  have w1 : f1.bits.val = 44 := by rw [q1.2.1]; rfl
  have w2 : f2.bits.val = 23 := by rw [q2.2.1]; rfl
  have w3 : f3.bits.val = 44 := by rw [q3.2.1]; rfl
  have hfl : form.length = 4 := by simp [alloc.vec.Vec.length, hfe]
  step as ⟨v7, hv7⟩
  have hv7' : v7 = f0 := by rw [hv7]; simp [hfe]
  subst hv7'
  step with Bits.vector_write_values_spec fpLaws v7 (alloc.vec.Vec.with_capacity U8 i4) (alloc.vec.Vec.deref pl.entries)
    (by rw [hdv]; exact pl2) (by omega) (by rw [hdv]; exact hl0) (by rw [w0]; exact res_fp _)
    (by rw [w0]; have := pkUsizeBig; omega)
    (by simp only [Code.with_capacity_val, List.length_nil, Nat.zero_add]; rw [w0]; have := pkUsizeBig; omega) as ⟨out1, ho1⟩
  have hlo1 : out1.val.length = (44 * v7.count.val + 7) / 8 := by
    have := congrArg List.length ho1
    simp [bytes, Code.with_capacity_val, hdv, hl0, w0] at this; exact this
  step as ⟨v8, hv8⟩
  have hv8' : v8 = f1 := by rw [hv8]; simp [hfe]
  subst hv8'
  step with Bits.vector_write_values_spec fpLaws v8 out1 (alloc.vec.Vec.deref kp.entries)
    (by rw [hdv]; exact kp2) (by omega) (by rw [hdv]; exact hl1) (by rw [w1]; exact res_fp _)
    (by rw [w1]; have := pkUsizeBig; omega) (by rw [hlo1, w1]; have := pkUsizeBig; omega) as ⟨out2, ho2⟩
  have hlo2 : out2.val.length = (44 * v7.count.val + 7) / 8 + (44 * v8.count.val + 7) / 8 := by
    have := congrArg List.length ho2
    simp [bytes, hdv, hl1, w1, hlo1] at this; omega
  have hfl2 : form.length = 4 := hfl
  step as ⟨v9, hv9⟩
  have hv9' : v9 = f2 := by rw [hv9]; simp [hfe]
  subst hv9'
  step with Bits.vector_write_values_spec fqLaws v9 out2 (alloc.vec.Vec.deref kq.entries)
    (by rw [hdvq]; exact kq2) (by omega) (by rw [hdvq]; exact hl2) (by rw [w2]; exact res_fq _)
    (by rw [w2]; have := pkUsizeBig; omega) (by rw [hlo2, w2]; have := pkUsizeBig; omega) as ⟨out3, ho3⟩
  have hlo3 : out3.val.length = (44 * v7.count.val + 7) / 8 + (44 * v8.count.val + 7) / 8 + (23 * v9.count.val + 7) / 8 := by
    have := congrArg List.length ho3
    simp [bytes, hdvq, hl2, w2, hlo2] at this; omega
  step as ⟨v10, hv10⟩
  have hv10' : v10 = f3 := by rw [hv10]; simp [hfe]
  subst hv10'
  step with Bits.vector_write_values_spec fpLaws v10 out3 (alloc.vec.Vec.deref cv.told)
    (by rw [hdv]; exact hcv2) (by omega) (by rw [hdv]; exact hl3) (by rw [w3]; exact res_fp _)
    (by rw [w3]; have := pkUsizeBig; omega) (by rw [hlo3, w3]; have := pkUsizeBig; omega) as ⟨out4, ho4⟩
  have r0 := residues_fp pl.entries _ (fun (y : Party G × ℕ) => ((packBody H.l.task H.l.party H.own).deal false y.1 y.2).1) he0
  have r1 := residues_fp kp.entries _ (fun (y : Party G × ℕ) => ((packBody H.l.task H.l.party H.own).deal true y.1 y.2).1) he1
  have r2 := residues_fq kq.entries _ (fun (y : Party G × ℕ) => ((packBody H.l.task H.l.party H.own).deal true y.1 y.2).2) he2
  have r3 := residues_fp cv.told _ (fun n => ((packBody H.l.task H.l.party H.own).toCoordinator n).1) he3
  refine ⟨hmade, ?_, hties, ht2⟩
  rw [ho4, ho3, ho2, ho1, entryBytes_words, r0, r1, r2, r3, w0, w1, w2, w3]
  simp [Code.with_capacity_val]
end Refine.MoulinMajorityFull.Packed
