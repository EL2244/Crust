import Refine.MoulinMajorityFull.Proof.PackedDeal
import Refine.MoulinMajorityFull.Proof.PackedDealCount
import Refine.MoulinMajorityFull.Proof.PackedDealForms
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
@[step] theorem entries_form_spec (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t) {i : Party G}
    (hi : i ∈ t.parties) (dealer : U8) (hd : dealer.val = G.point i) :
    x.entries_form dealer ⦃ v => VecsAre v ((packing t i 2 {}).map (·.1)) ⦄ := by
  have hc := counts_le ht
  have hb := bounds ht
  obtain ⟨ha0, hai0⟩ := sPts_place (t := t) hi
  have ha : (sPts t).idxOf dealer.val < (sPts t).length := by rw [hd]; exact ha0
  have hai : (sPts t).getD ((sPts t).idxOf dealer.val) 0 = G.point i := by rw [hd]; exact hai0
  have hk2 : 1 ≤ x.k.val := by rw [hx.k]; have := hb.2.2.2.2.1; omega
  have hmem : dealer.val ∈ sPts t := by rw [hd]; exact List.mem_map.2 ⟨i, by simp [holders, hi], rfl⟩
  have e0 := entries_count ht false false (count t false).1 hi ha hai
  have e1 := entries_count ht true false (count t true).1 hi ha hai
  have e2 := entries_count ht true true (count t true).2 hi ha hai
  have hcov : dealingsN (Packed.width t) (coverCount t) = coverDealings t := by
    rw [dealingsN, if_neg (by omega), coverings_eq t hb.1]; rfl
  unfold packed.deal.PackedDeals.entries_form
  step with layout_entries_spec hx.plain (fits_of ht false hc.1) dealer as ⟨n0, h0⟩
  step with pk_values_spec n0 as ⟨v0, hv0⟩
  step with layout_entries_spec hx.kept (fits_of ht true hc.2.1) dealer as ⟨n1, h1⟩
  step with pk_values_spec n1 as ⟨v1, hv1⟩
  step with layout_entries_spec hx.kept_q (fits_of ht true hc.2.2.1) dealer as ⟨n2, h2⟩
  step with pk_values_q_spec n2 as ⟨v2, hv2⟩
  step as ⟨km, hkm⟩
  step with layout_dealings_spec hx.covers as ⟨dc, hdc⟩
  have hdc' : dc.val ≤ 2 ^ 21 := by rw [hdc, hcov]; exact coverings_le ht
  have hkm' : km.val ≤ 62 := by have := hb.2.2.2.2.2.1; rw [hkm, hx.k]; omega
  have hmul : km.val * dc.val ≤ 62 * 2 ^ 21 := Nat.mul_le_mul hkm' hdc'
  step as ⟨n3, hn3⟩
  step with pk_values_spec n3 as ⟨v3, hv3⟩
  simp only [if_pos hmem] at h0 h1 h2
  simp only [degree, if_false, if_true, Bool.false_eq_true] at e0 e1 e2
  have f0 : n0.val = (toldAt t i (false, false, (count t false).1)).length := by
    rw [h0, ← e0]; simp only [sPts, List.length_map]
  have f1 : n1.val = (toldAt t i (true, false, (count t true).1)).length := by
    rw [h1, ← e1]; simp only [wPts, sPts, List.length_map]
  have f2 : n2.val = (toldAt t i (true, true, (count t true).2)).length := by
    rw [h2, ← e2]; simp only [wPts, sPts, List.length_map]
  have f3 : n3.val = (t.slots - 1) * coverDealings t := by rw [hn3, hkm, hdc, hcov, hx.k]
  rw [f0] at hv0; rw [f1] at hv1; rw [f2] at hv2; rw [f3] at hv3
  simp only [Std.lift, Std.Array.to_slice, alloc.slice.Slice.into_vec, bind_tc_ok, spec_ok, Array.make]
  rw [VecsAre, packing_two_forms]
  exact .cons hv0 (.cons hv1 (.cons hv2 (.cons hv3 .nil)))

omit X in
@[step] theorem sums_form_spec (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t) {j : Party G}
    (hj : j ∈ t.parties) (seat : U8) (hd : seat.val = G.point j) :
    x.sums_form seat ⦃ v => VecsAre v (Field.pieceAt t j (.packed 2)).1 ⦄ := by
  have hc := counts_le ht
  have hb := bounds ht
  have hs := seat_counts ht
  have hf : t.f ≤ 255 := by have := hs.2.2.2.2.2.1; have := hs.2.2.2.2.2.2.1; have := hb.2.2.1; omega
  have hdg : deg t ≤ 255 := by show t.f + t.slots - 1 ≤ 255; have := hb.2.2.2.2.2.1; omega
  unfold packed.deal.PackedDeals.sums_form
  step with layout_sum_count_spec hx.plain (fits_of ht false hc.1) hdg seat as ⟨n0, h0⟩
  step with pk_values_spec n0 as ⟨v0, hv0⟩
  step with layout_sum_count_spec hx.kept (fits_of ht true hc.2.1) hf seat as ⟨n1, h1⟩
  step with pk_values_spec n1 as ⟨v1, hv1⟩
  step with layout_sum_count_spec hx.kept_q (fits_of ht true hc.2.2.1) hf seat as ⟨n2, h2⟩
  step with pk_values_q_spec n2 as ⟨v2, hv2⟩
  have e0 := openD_count ht false hj false (count t false).1
  have e1 := openD_count ht true hj false (count t true).1
  have e2 := openD_count ht true hj true (count t true).2
  simp only [degree, if_false, if_true, Bool.false_eq_true] at e0 e1 e2
  rw [hd] at h0 h1 h2
  rw [show sPts t = (holders t false).map G.point from rfl, e0] at h0
  rw [show wPts t = (holders t true).map G.point from rfl, e1] at h1
  rw [show wPts t = (holders t true).map G.point from rfl, e2] at h2
  rw [h0] at hv0; rw [h1] at hv1; rw [h2] at hv2
  simp only [Std.lift, Std.Array.to_slice, alloc.slice.Slice.into_vec, bind_tc_ok, spec_ok, Array.make]
  rw [VecsAre, pieceAt_two]
  exact .cons hv0 (.cons hv1 (.cons hv2 .nil))

omit X in
@[step] theorem deals_entry_bytes_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t) {i : Party G}
    (hi : i ∈ t.parties) (dealer : U8) (hd : dealer.val = G.point i) :
    x.entry_bytes dealer ⦃ r => r.val = Form.size ((packing t i 2 {}).map (·.1)) ⦄ := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw64]
  have hb := bounds ht
  have hcn := counts_le ht
  have pl (c : ℕ) (hc : c ≤ 2 ^ 26) (y1 y2 : Bool) : (toldAt t i (y1, y2, c)).length ≤ 128 * 2 ^ 26 :=
    (toldAt_len_le ht i _).trans (Nat.mul_le_mul_left _ ((per_le_self _ _ hb.1).trans hc))
  have h0 := pl _ hcn.1 false false
  have h1 := pl _ hcn.2.1 true false
  have h2 := pl _ hcn.2.2.1 true true
  have h3 : (t.slots - 1) * coverDealings t ≤ 62 * 2 ^ 21 := Nat.mul_le_mul (by have := hb.2.2.2.2.2.1; omega) (coverings_le ht)
  have hsz : Form.size ((packing t i 2 {}).map (·.1)) ≤ 2 ^ 40 := by
    rw [packing_two_forms]
    simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, MoulinMajority.width, Bool.false_eq_true, if_false, if_true]
    omega
  unfold packed.deal.PackedDeals.entry_bytes
  step with entries_form_spec ht hx hi dealer hd as ⟨v, hv⟩
  have hff : List.Forall₂ FormIs v.val ((packing t i 2 {}).map (·.1)) := hv
  obtain ⟨hlen, hle, -⟩ := Bits.forms_fit hff
  have hdr : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hs : ∀ w ∈ (alloc.vec.Vec.deref v).val, w.count.val * w.bits.val ≤ Usize.max := by
    intro w hw
    rw [hdr] at hw
    obtain ⟨y, hy, hwy⟩ := forall₂_mem_left hff w hw
    have := hle y hy
    rw [hwy.1, hwy.2.1, hmax]
    have : Form.size [y] = (y.2 * MoulinMajority.width y.1 + 7) / 8 := by simp [Form.size]
    omega
  exact spec_mono (Bits.wire_len_spec _ hs (by rw [hmax, hdr]; omega)) fun r hr => by rw [hr, hdr]; exact hlen

omit X in
@[step] theorem entry_bytes_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {c : quorum.Quorum} (hc : QuorumIs c t) (tries : Usize) (htr : tries.val = t.attempts) :
    packed.deal.entry_bytes c tries ⦃ r => r.val = (t.partyList.getLast?).elim 0 (fun i => Form.size ((packing t i 2 {}).map (·.1))) ∧
      ∀ i ∈ t.parties, Form.size ((packing t i 2 {}).map (·.1)) ≤ r.val ⦄ := by
  have hb := bounds ht
  have hnew : t.receivers = ∅ := Task.new_packed ht.packed
  have hnp : NewPoints t := fun k hk => by simp [Task.receiverList, hnew] at hk
  have hsm : Small t := by
    unfold Small; have := hb.2.2.1; have := seat_counts ht
    simp only [Task.receiverList, hnew, Finset.sort_empty, List.append_nil, Task.partyList, Finset.length_sort]; scalar_tac
  have hlen : 0 < t.partyList.length := by
    have := (seat_counts ht).2.2.2.1; simp only [Task.partyList, Finset.length_sort]; omega
  obtain ⟨l, hl⟩ : ∃ l, t.partyList.getLast? = some l := by
    cases h : t.partyList.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at h; rw [h] at hlen; simp at hlen
    | some l => exact ⟨l, rfl⟩
  have hll : t.partyList[t.partyList.length - 1]'(by omega) = l := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl; exact Option.some.inj hl
  have hlo : l ∈ t.parties := by
    have : t.partyList[t.partyList.length - 1]'(by omega) ∈ t.partyList := List.getElem_mem _
    rw [hll] at this; simpa [Task.partyList] using this
  unfold packed.deal.entry_bytes
  step with quorum_points_spec ht.setup hnp hc hsm .Old as ⟨seats, hs⟩
  step with deal_of_spec hw64 ht hc tries htr as ⟨pd, hpd⟩
  have hsl : seats.val.length = t.partyList.length := by
    have := congrArg List.length hs; simpa [nats, sideParties] using this
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hs' : seats.val.map (·.val) = t.partyList.map G.point := by simpa [nats, sideParties] using hs
  have hli : t.partyList[t.partyList.length - 1]? = some l := by rw [← List.getLast?_eq_getElem?]; exact hl
  have hi1' : i1.val = t.partyList.length - 1 := by rw [hi1]; simp [hsl]
  have hi2' : i2.val = G.point l := by
    have e : (seats.val.map (·.val))[i1.val]? = some (G.point l) := by rw [hs', List.getElem?_map, hi1', hli]; rfl
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hi1', hsl]; omega)] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [hi2]; exact e
  apply spec_mono (deals_entry_bytes_spec hw64 ht hpd hlo i2 hi2')
  intro r hr
  refine ⟨by rw [hl]; exact hr, fun i hi => ?_⟩
  rw [hr, packing_two_forms, packing_two_forms]
  simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have m := fun x => toldAt_le_last t x hl i hi
  have m0 := m (false, false, (count t false).1)
  have m1 := m (true, false, (count t true).1)
  have m2 := m (true, true, (count t true).2)
  have d (a b w : ℕ) (h : a ≤ b) : (a * w + 7) / 8 ≤ (b * w + 7) / 8 :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 7)
  have := d _ _ (MoulinMajority.width false) m0; have := d _ _ (MoulinMajority.width false) m1; have := d _ _ (MoulinMajority.width true) m2
  omega
end Refine.MoulinMajorityFull.Packed
