import Refine.MoulinMajorityFull.Proof.DealTakeAdd
import Refine.MoulinMajorityFull.Proof.DealTakeBase
import Refine.MoulinMajorityFull.Proof.DealTakeLoops
import Refine.MoulinMajorityFull.Proof.DealTakePairs
import Refine.MoulinMajorityFull.Proof.DealTakeSum
open Common Moulin MoulinMajority.Check
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Bits
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

section
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

set_option maxHeartbeats 1000000 in
theorem deal_points_spec (L : Laws I m) (hm : m = Moulin.P ∨ m = q) {bw : U32} (hB : I.BITS = ok bw) (hb : bw.val ≤ 64)
    (h0 : 0 < bw.val) (hbw : bw.val = width (decide (m = q))) (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage}
    (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task)
    (hnp : NewPoints H.l.task) {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (hu : DealUnspent H b)
    (hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party)
    (hrun : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (own : secret.Secret (alloc.vec.Vec F))
    (hown : x.place.val < dealersEnd H.l.task →
      (show alloc.vec.Vec F from own).val.length = ceilDiv (dealCount H.l.task b m) H.l.task.width ∧
      Goods L (show alloc.vec.Vec F from own).val)
    (form : Slice wire.Vector) (hform : List.Forall₂ VecIs form.val (dealForm H.l.task b))
    (got : Slice U8) (hgot : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → dealsOf H.l.task b x.place.val k →
      dealSize H.l.task b * sentBefore x.place.val (dealsOf H.l.task b x.place.val) k + dealStart H.l.task b m +
        dealLength H.l.task b m ≤ got.val.length)
    (room : Usize) (hroom : dealCount H.l.task b m + room.val ≤ Usize.max)
    (hcap : (H.l.task.plan.count H.l.task b).1 ≤ 4194302 ∧ (H.l.task.plan.count H.l.task b).2 ≤ 4194302) :
    d.points I x own form got room ⦃ r => Goods L (show alloc.vec.Vec F from r).val ∧
      (show alloc.vec.Vec F from r).val.map L.val = (List.range (dealCount H.l.task b m)).map fun n =>
        ∑ k ∈ range (dealersEnd H.l.task), ((G.point (placeParty H.l.task k H.l.party) : ℕ) : ZMod m) ^ (n % H.l.task.width) *
          heldFin L H b bw.val x.place.val (dealSize H.l.task b) (dealStart H.l.task b m) (dealLength H.l.task b m) (bytes got.val)
            (show alloc.vec.Vec F from own).val k (n / H.l.task.width) ⦄ := by
  have hcrew := hx.group
  unfold engine.deal.Deal.points
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with deal_dealings_spec L ok ht hcrew hs hd hm as ⟨count, hcount⟩
  simp only [P_eq, bind_tc_ok]
  obtain ⟨mo, emo, hmo⟩ := spec_imp_exists L.modulus
  simp only [emo, bind_tc_ok]
  have hw0 := width_pos ok ht
  have hform' : List.Forall₂ FormIs form.val (dealForm H.l.task b) := hform.imp fun _ _ h => h
  obtain ⟨hsz, hsub, -⟩ := forms_fit hform'
  have hfl : form.val.length = 2 := by simpa [dealForm] using hform.length_eq
  have hf0 : FormIs (form.val[0]'(by omega)) (false, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width) := by
    have := hform'.get (i := 0) (by omega) (by simp [dealForm]); simpa [dealForm] using this
  have hf1 : FormIs (form.val[1]'(by omega)) (true, ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width) := by
    have := hform'.get (i := 1) (by omega) (by simp [dealForm]); simpa [dealForm] using this
  have hvecv : (if mo = 16476570255361#u64 then Result.ok 0#usize else Result.ok 1#usize) =
      Result.ok (if m = Moulin.P then 0#usize else 1#usize) := by
    by_cases hP : m = Moulin.P
    · rw [if_pos (by scalar_tac), if_pos hP]
    · rw [if_neg (by intro e; apply hP; rw [← hmo, e]; rfl), if_neg hP]
  rw [hvecv, bind_tc_ok]
  have hw2 := pts_width_two ok ht
  have hcP := pts_per_small hcap.1 hw2
  have hcQ := pts_per_small hcap.2 hw2
  have hfv : form.val = [form.val[0]'(by omega), form.val[1]'(by omega)] := by
    apply List.ext_getElem (by simp [hfl]); intro n h1 h2
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have hcb : ∀ v ∈ form.val, v.count.val * v.bits.val ≤ 268435456 := by
    intro v hv; rw [hfv] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rw [hf0.1, hf0.2.1, show width false = 44 from rfl]; omega
    · rw [hf1.1, hf1.2.1, show width true = 23 from rfl]; omega
  have hszv : lenAll form.val = dealSize H.l.task b := hsz
  have hszb : dealSize H.l.task b ≤ 67108864 := by
    have e : dealSize H.l.task b = (ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width * 44 + 7) / 8 +
        ((ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width * 23 + 7) / 8 + 0) := rfl
    rw [e]; omega
  have hbig := pts_usize_big
  step with wire_len_spec form (fun v hv => (hcb v hv).trans (by omega)) (by rw [hszv]; omega) as ⟨size, hsize⟩
  have hqP : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  set vi : Usize := if m = Moulin.P then 0#usize else 1#usize with hvi
  have hviv : vi.val = dealVec m := by rw [hvi]; unfold dealVec; split <;> rfl
  have hvlt : vi.val < 2 := by rw [hviv]; unfold dealVec; split <;> omega
  have hvform : FormIs (form.val[vi.val]'(by omega)) (decide (m = q), ceilDiv (dealCount H.l.task b m) H.l.task.width) := by
    simp only [hviv, dealVec, dealCount]
    rcases hm with rfl | rfl
    · simpa [show Moulin.P ≠ q from hqP.symm] using hf0
    · simpa [hqP] using hf1
  have hstartv : lenAll (form.val.take vi.val) = dealStart H.l.task b m := by
    rw [hviv, hfv]; unfold dealVec dealStart
    rcases hm with rfl | rfl
    · simp [lenAll]
    · simp [hqP, lenAll, lenOf_form hf0]
  step as ⟨sl, hsl, hsll⟩
  have hslv : sl.val = form.val.take vi.val := by rw [hsl]; simp [List.slice]
  have hlenb : dealLength H.l.task b m ≤ 67108864 := by
    have := hsub (decide (m = q), ceilDiv (dealCount H.l.task b m) H.l.task.width) (by
      unfold dealForm dealCount; rcases hm with rfl | rfl
      · simp [show Moulin.P ≠ q from hqP.symm]
      · simp [hqP])
    unfold dealLength; exact this.trans (by simpa [dealSize] using hszb)
  step with wire_len_spec sl (fun v hv => (hcb v (by rw [hslv] at hv; exact List.mem_of_mem_take hv)).trans (by omega))
    (by rw [hslv]; have := pts_lenAll_take form.val vi.val; omega) as ⟨start, hstart⟩
  step as ⟨v, hv⟩
  step with form_len_spec (hv ▸ hvform) (by unfold dealLength at hlenb; omega) as ⟨length, hlength⟩
  step with quorum_places_spec hcrew hs .Dealers as ⟨dealers, hd1, hd2⟩
  have hDs : dealers.start.val = 0 := by rw [hd1]; rfl
  have hDe : dealers.end.val = dealersEnd H.l.task := by rw [hd2]; rfl
  have hDle : dealersEnd H.l.task ≤ 128 := by
    have e1 := dealersEnd_le H.l.task
    have e2 : H.l.task.partyList.length = (H.l.task.parties).card := by simp [Task.partyList]
    have e3 := pts_olds_le ok ht
    omega
  have hcnt : count.val ≤ 4194304 := by
    rw [hcount]; unfold dealCount; split
    · exact hcP.trans (by norm_num)
    · exact hcQ.trans (by norm_num)
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = dealersEnd H.l.task := by rw [hi2, hDe, hDs]; rfl
  have hcD : count.val * i2.val ≤ 536870912 := by rw [hi2v]; exact (Nat.mul_le_mul hcnt hDle).trans (by norm_num)
  step as ⟨i3, hi3⟩
  obtain ⟨zr, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  simp only [ez, bind_tc_ok]
  step as ⟨v1, hv1⟩
  all_goals try exact L.clone _
  step as ⟨held, hheld⟩
  have hrange : dealers = ⟨0#usize, dealers.end⟩ := pts_range_zero dealers hDs
  have hst0 : dealers.start = 0#usize := by rw [hrange]
  rw [hst0, hrange]
  have hsizev : size.val = dealSize H.l.task b := by rw [hsize, hszv]
  have hstartv' : start.val = dealStart H.l.task b m := by rw [hstart, hslv, hstartv]
  have hlengthv : length.val = dealLength H.l.task b m := by rw [hlength]; rfl
  have hwid : bw.val = width (decide (m = q)) := hbw
  have hdeals : ∀ k : Usize, k.val < dealers.end.val → k ≠ x.place →
      x.quorum.val.deals d.«to» k x.place ⦃ r => r = dealsOf H.l.task b x.place.val k.val ⦄ := by
    intro k hk _
    have hside : d.«to» = dealSide H.l.task b := by rw [hd.side]; rfl
    rw [hside]
    have hkl : k.val < (allParties H.l.task).length := by
      have := dealersEnd_le H.l.task; simp only [allParties, List.length_append]; omega
    exact quorum_deals_spec ok ht hcrew hs b k x.place hkl
  step with deal_points_loop0_spec L hB hb h0 d x own got x.quorum.val count size start length dealers.end
    (dealsOf H.l.task b x.place.val) hdeals (by rw [hDe, ← hi2v]; omega)
    (fun h => by rw [hcount]; exact hown (by rw [← hDe]; exact h))
    (fun k hk hne hdk => by rw [hsizev, hstartv', hlengthv]; exact hgot k (by rw [← hDe]; exact hk) hne hdk)
    (by rw [hlengthv]; omega)
    (by rw [hlengthv, hwid, hcount, dealLength]; exact pts_read_enough _ _ (by unfold width; split <;> omega))
    held (by rw [hheld, hv1, List.length_replicate, hi3, hi2v, hDe])
    (fun y hy => by rw [hheld, hv1] at hy; rw [List.eq_of_mem_replicate hy]; exact ⟨hz1, hz2⟩)
    as ⟨held1, seeded, seeded_at, sent, sent_at, hH⟩
  obtain ⟨hH1, hH2, hH3, hH4, hH5, hH6, hH7⟩ := hH
  step as ⟨v2, back, hv2, hback⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  subst hv2 hback
  have hcS : count.val ≤ 2 ^ 21 := by
    rw [hcount]; unfold dealCount; split
    · exact hcP
    · exact hcQ
  have hDle' : dealers.end.val ≤ dealersEnd H.l.task := le_of_eq hDe
  have hH4' : seeded.deref.val.map (fun a => a.val.map (·.val)) = pairsBelow x.place.val dealers.end.val (fun k => decide (k ≠ x.place.val ∧ (!dealsOf H.l.task b x.place.val k) = true)) := by
    simpa [alloc.vec.Vec.deref] using hH4
  have hH5' : seeded_at.deref.val.map (·.val) = startsBelow count.val dealers.end.val (fun k => decide (k ≠ x.place.val ∧ (!dealsOf H.l.task b x.place.val k) = true)) := by
    simpa [alloc.vec.Vec.deref] using hH5
  have hH6' : sent.deref.val.map (fun a => a.val.map (·.val)) = pairsBelow x.place.val dealers.end.val (fun k => decide (k ≠ x.place.val ∧ dealsOf H.l.task b x.place.val k = true)) := by
    simpa [alloc.vec.Vec.deref] using hH6
  have hH7' : sent_at.deref.val.map (·.val) = startsBelow count.val dealers.end.val (fun k => decide (k ≠ x.place.val ∧ dealsOf H.l.task b x.place.val k = true)) := by
    simpa [alloc.vec.Vec.deref] using hH7
  obtain ⟨hsS, hiS⟩ := pts_starts_fit hH4' hH5'
  obtain ⟨hsT, hiT⟩ := pts_starts_fit hH6' hH7'
  have hvl : v2.slice.val.length = count.val * dealers.end.val := hH1
  step with deal_add_streams_spec L hm f hx hl hn hd.kept (spells_toStr "point" (by decide +kernel)) true seeded.deref
    (pts_pairs_ok hx hpart hrun hDle' (fun k hk => by simp at hk; exact hk.1) hH4') v2.slice hH2 seeded_at.deref
    hsS count hcS (fun k hk => by rw [hvl]; exact hiS k hk)
    (fun k hk => by
      have := pts_pairs_unspent hx hm hu (w := "point") (by simp) hpart hDle' (fun k hk => by simp at hk; exact hk.1) hH4' k hk
      rwa [← hcount] at this)
    as ⟨s4, h4a, h4b, h4c⟩
  step as ⟨v4, back2, hv4, hback2⟩
  subst hv4 hback2
  have hs4l : s4.val.length = count.val * dealers.end.val := by rw [h4a, hvl]
  step with deal_add_streams_spec L hm f hx hl hn hd.kept (spells_toStr "deal" (by decide +kernel)) false sent.deref
    (pts_pairs_ok hx hpart hrun hDle' (fun k hk => by simp at hk; exact hk.1) hH6') s4 h4b sent_at.deref
    hsT count hcS (fun k hk => by rw [hs4l]; exact hiT k hk)
    (fun k hk => by
      have := pts_pairs_unspent hx hm hu (w := "deal") (by simp) hpart hDle' (fun k hk => by simp at hk; exact hk.1) hH6' k hk
      rwa [← hcount] at this)
    as ⟨s8, h8a, h8b, h8c⟩
  step with quorum_points_spec ok hnp hcrew hs .Dealers as ⟨v6, hv6⟩
  step with points_numbers_spec L v6.deref as ⟨nodes, hn1, hn2⟩
  step with deal_width_spec ok ht hcrew hs d as ⟨width, hwv⟩
  step with deal_points_loop1_spec L nodes hn1 width (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) nodes.len) (by simp [alloc.vec.Vec.with_capacity]) as ⟨table1, ht1, ht2, ht3⟩
  have hrow : ∀ v ∈ table1.val, width.val ≤ v.val.length := by
    intro v hv
    have := List.mem_map_of_mem (f := fun r => r.val.map L.val) hv
    rw [ht3] at this
    obtain ⟨n, _, e⟩ := List.mem_map.1 this
    have := congrArg List.length e; simp [powL] at this; omega
  step with deal_points_loop2_spec nodes table1 width (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) width) zr (by simp [alloc.vec.Vec.with_capacity]) ht1 hrow as ⟨weights1, hw1⟩
  step with deal_count_spec L hd hm as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨points1, hp1⟩
  step with deal_count_spec L hd hm as ⟨i10, hi10⟩
  step with deal_points_loop3_spec L i10 points1 (by rw [hp1]; simp [alloc.vec.Vec.with_capacity]) as ⟨points2, hq1, hq2⟩
  step as ⟨v8, hv8⟩
  step as ⟨v9, back4, hv9, hback4⟩
  subst hv8 hv9 hback4
  have hdr : (({ slice := s8 } : alloc.vec.Vec F).deref).val = s8.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hw8 : ∀ w ∈ weights1.deref.val, Goods L w.val := by
    intro w hw
    have hw0 : w ∈ weights1.val := by simpa [alloc.vec.Vec.deref] using hw
    have hw' : w.val ∈ weights1.val.map (fun x => x.val) := List.mem_map_of_mem hw0
    rw [hw1] at hw'
    obtain ⟨r, _, e⟩ := List.mem_map.1 hw'
    intro y hy
    rw [← e] at hy
    obtain ⟨v, hv, ev⟩ := List.mem_map.1 hy
    rw [← ev, List.getD_eq_getElem?_getD]
    rcases h : v.val[r]? with _ | y'
    · exact hz1
    · exact ht2 v hv y' (List.mem_of_getElem? h)
  have ho9 : Goods L v9.slice.val := fun y hy => (hq2 y hy).1
  have hD128 : dealers.end.val ≤ 128 := by rw [hDe]; exact hDle
  have hdiv : (count.val * dealers.end.val) / count.val ≤ dealers.end.val := Nat.div_le_of_le_mul le_rfl
  have hc8 : (({ slice := s8 } : alloc.vec.Vec F).deref).val.length / count.val < 2 ^ 32 := by
    rw [hdr, h8a, hs4l]; omega
  have hb8 : 64 * ((({ slice := s8 } : alloc.vec.Vec F).deref).val.length / count.val) ≤ Usize.max := by
    rw [hdr, h8a, hs4l]; omega
  have hwd : H.l.task.width ≤ 128 := by
    have hd : H.l.task.dealers.length = dealersEnd H.l.task := by
      rw [dealers_eq, List.length_take]; exact min_eq_left (dealersEnd_le _)
    rw [Task.width, hd]; omega
  have hcS' : count.val ≤ 2097152 := by simpa using hcS
  have hat8 : ∀ g < count.val, ∀ r < weights1.deref.val.length,
      (Array.make 2#usize [width, 1#usize] (by simp)).val[0]!.val * g +
        (Array.make 2#usize [width, 1#usize] (by simp)).val[1]!.val * r ≤ Usize.max := by
    intro g hg r hr
    have hwl : weights1.deref.val.length = width.val := by
      have := congrArg List.length hw1; simpa [alloc.vec.Vec.deref] using this
    simp only [Array.make]
    have h1 : width.val * g ≤ 128 * 2097152 := Nat.mul_le_mul (by omega) (by omega)
    simp; omega
  step with points_mix_spec L ({ slice := s8 } : alloc.vec.Vec F).deref count weights1.deref v9.slice
    (Array.make 2#usize [width, 1#usize] (by simp)) (hdr ▸ h8b)
    hw8 ho9 hc8 hb8 hat8 as ⟨s13, hm1, hm2, hm3⟩
  refine ⟨hm2, ?_⟩
  show s13.val.map L.val = _
  have ha0 : (Array.make 2#usize [width, 1#usize] (by simp)).val[0]!.val = H.l.task.width := by simp [Array.make, hwv]
  have ha1 : (Array.make 2#usize [width, 1#usize] (by simp)).val[1]!.val = 1 := by simp [Array.make]
  rw [hm3, hdr, ha0, ha1]
  obtain ⟨_, hseat⟩ := pts_place (x := x) (H := H) ⟨s, hx⟩
  have hdl : H.l.task.dealers = (allParties H.l.task).take (dealersEnd H.l.task) := by
    have := placesOf_parties H.l.task .Dealers; simpa [placesOf, sideParties, allParties] using this.symm
  have hnode : nodes.val.map L.val = (List.range (dealersEnd H.l.task)).map fun k =>
      ((G.point (placeParty H.l.task k H.l.party) : ℕ) : ZMod m) := by
    rw [hn2, numL]
    have e6 : v6.deref.val.map (·.val) = nats v6.val := by simp [alloc.vec.Vec.deref, nats]
    rw [e6, hv6, sideParties, hdl]
    apply List.ext_getElem (by simp; have := dealersEnd_le H.l.task; simp [allParties]; omega)
    intro k h1 h2
    simp [placeParty, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp at h2; have := dealersEnd_le H.l.task; simp [allParties] at *; omega)]; rfl
  have hws : weights1.deref.val.map (fun w => w.val.map L.val) = (List.range H.l.task.width).map fun r =>
      (List.range (dealersEnd H.l.task)).map fun k => ((G.point (placeParty H.l.task k H.l.party) : ℕ) : ZMod m) ^ r := by
    have e1 : weights1.deref.val = weights1.val := by simp [alloc.vec.Vec.deref]
    have e2 : weights1.val.map (fun w => w.val.map L.val) = (weights1.val.map (·.val)).map (fun l => l.map L.val) := by
      simp
    rw [e1, e2, hw1, List.map_map, ← hwv]
    apply List.map_congr_left
    intro r hr
    simp only [List.mem_range] at hr
    have e3 : (table1.val.map fun v => v.val.getD r zr).map L.val =
        (table1.val.map fun v => v.val.map L.val).map fun l => l.getD r (L.val zr) := by
      simp only [List.map_map]; apply List.map_congr_left; intro v _
      simp [List.getD_eq_getElem?_getD]
    simp only [Function.comp_def]
    rw [e3, ht3, show (nodes.val.map fun n => powL (L.val n) width.val) = (nodes.val.map L.val).map (fun v => powL v width.val) by
      rw [List.map_map]; rfl, hnode, List.map_map, List.map_map]
    apply List.map_congr_left
    intro k _
    simp [powL, List.getD_eq_getElem?_getD, hr]
  refine pts_points_sum (dealersEnd H.l.task) count.val H.l.task.width (dealCount H.l.task b m) hw0 _ _ _
    (by simp [h8a, hs4l, hDe]) (fun k hk g hg => ?_) _ hws _ (by rw [List.length_map]; exact hq1.trans hi10)
    (by rw [hcount]; exact pts_le_mul_per _ _ hw0)
  have hik : count.val * k + g < count.val * dealers.end.val := by
    have := Nat.mul_le_mul_left count.val (show k + 1 ≤ dealers.end.val by omega); rw [Nat.mul_succ] at this; omega
  rw [h8c _ (by rw [hs4l]; exact hik), h4c _ (by rw [hvl]; exact hik)]
  rw [show (v2.slice.val.map L.val).getD (count.val * k + g) 0 = (v2.val.map L.val).getD (count.val * k + g) 0 from rfl,
    hH3 k (by omega) g hg, if_pos (by omega)]
  rw [hH5', pts_dealAddedAt_row m H "point" b _ _ _ _ _ hH4' true (by omega) hg]
  rw [hH7', pts_dealAddedAt_row m H "deal" b _ _ _ _ _ hH6' false (by omega) hg]
  rw [hseat, hsizev, hstartv', hlengthv]
  unfold heldFin dealDraw
  by_cases h1 : k = x.place.val
  · simp [h1]
  · by_cases h2 : dealsOf H.l.task b x.place.val k = true
    · simp only [h2, ne_eq, h1, not_false_eq_true, Bool.not_true, Bool.false_eq_true, and_false, and_true,
        decide_false, decide_true, if_false, if_true, ite_false, ite_true, true_and]
      ring
    · have h2' : dealsOf H.l.task b x.place.val k = false := by simpa using h2
      simp only [h2', ne_eq, h1, not_false_eq_true, Bool.not_false, Bool.false_eq_true, and_false, and_true,
        decide_false, decide_true, if_false, if_true, ite_false, ite_true, true_and]
      ring

end
end Refine.MoulinMajorityFull
