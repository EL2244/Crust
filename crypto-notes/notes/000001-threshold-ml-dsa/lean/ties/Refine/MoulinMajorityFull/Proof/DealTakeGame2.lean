import Refine.MoulinMajorityFull.Proof.DealMath
import Refine.MoulinMajorityFull.Proof.DealTakeEntries
import Refine.MoulinMajorityFull.Proof.DealTakeGame
import MoulinMajority.Proof.Packed.SizeForms
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pts_sum_dealers {M : Type} [AddCommMonoid M] (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (f : Party G → M) (z : Party G) :
    ∑ k ∈ range (dealersEnd t), f (placeParty t k z) = ∑ j ∈ t.dealers.toFinset, f j := by
  have hD := dealersEnd_le t
  have hA := allParties_nodup ht
  rw [List.sum_toFinset _ (dealers_nodup t), pts_dealers_take]
  have e : ((allParties t).take (dealersEnd t)) = (List.range (dealersEnd t)).map fun k => placeParty t k z := by
    apply List.ext_getElem (by simp [allParties] at *; omega)
    intro n h1 h2; simp at h2
    simp [placeParty, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < (allParties t).length by simp [allParties] at *; omega)]
  rw [e, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

omit X in
theorem pts_partner {t : MoulinMajority.Task G} (ht : t.Ok) {k : ℕ} (hkA : k < (allParties t).length) (hk : k < dealersEnd t)
    {j : Party G} (hne : (allParties t)[k] ≠ j) : (allParties t)[k] ∈ t.partners j := by
  have hd := (dealersEnd_parties ht hkA).1 hk
  unfold Task.partners
  split
  · exact (List.mem_erase_of_ne hne).2 (by simpa [allParties] using List.getElem_mem hkA)
  · exact (List.mem_erase_of_ne hne).2 hd

theorem pts_points_game_p (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    {b : Bool} (hk : DealKeys H b) {fs : List (MoulinMajority.Field G)} {private' : Bytes}
    (hp : PrivateFits H.l.task H.l.party fs private') (i : ℕ) (hi : i < fs.length) (hfi : fs[i]? = some (.deal b))
    (o : PartyState G) (hok : o.streams = H.own.streams)
    (hoh : ∀ d ∈ (Field.deal b).sources H.l.task H.l.party,
      o.received b d = MoulinMajority.unpack (dealForm H.l.task b) (pieceAt (fieldForms (privateForms H.l.task H.l.party) fs i)
        (((Field.deal b).sources H.l.task H.l.party).idxOf d) (bytesOf (privateForms H.l.task H.l.party) fs i private')))
    (hrecv : H.l.party ∈ H.l.task.holders b) (hg21 : ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21) (ownP : List field.Fp)
    (hown : H.l.party ∈ H.l.task.dealers → ownP.map fpLaws.val = (List.range (ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width)).map
      fun g => (H.own.curve H.l.task H.l.party b (G.point H.l.party) g).1) :
    dealPointsL fpLaws H b 44 x.place.val (bytesOf (privateForms H.l.task H.l.party) fs i private') ownP =
      (List.range (H.l.task.plan.count H.l.task b).1).map fun n => (H.l.task.plan.points H.l.task H.l.party o b n).1 := by
  obtain ⟨hme, hseat⟩ := place_party hx.place
  have hw0 := width_pos ok ht
  have hqP : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have hdc : dealCount H.l.task b Moulin.P = (H.l.task.plan.count H.l.task b).1 := by simp [dealCount]
  apply List.ext_getElem (by simp [dealPointsL, hdc])
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [dealPointsL, List.getElem_map, List.getElem_range]
  rw [Plan.points, if_pos hrecv, outputs_fst, if_pos h2, ← pts_sum_dealers ok ht _ H.l.party]
  refine Finset.sum_congr rfl fun k hkr => ?_
  congr 1
  have hA := allParties_nodup ht
  have hkD : k < dealersEnd H.l.task := Finset.mem_range.1 hkr
  have hkA : k < (allParties H.l.task).length := by have := dealersEnd_le H.l.task; simp [allParties] at *; omega
  have hg : n / H.l.task.width < ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width := by
    rw [Nat.div_lt_iff_lt_mul hw0]; have := pts_le_mul_per (H.l.task.plan.count H.l.task b).1 H.l.task.width hw0
    rw [Nat.mul_comm] at this; omega
  have hg' : n / H.l.task.width < 2 ^ 21 := lt_of_lt_of_le hg hg21
  rw [placeParty_eq _ hkA]
  unfold heldFin heldRow
  by_cases hkme : k = x.place.val
  · subst hkme
    have hdl : H.l.party ∈ H.l.task.dealers := hseat ▸ (dealersEnd_parties ht hme).1 hkD
    have hdk : dealsOf H.l.task b x.place.val x.place.val = false := by simp [dealsOf]
    simp only [hseat, if_true, hdk, ne_eq, not_true_eq_false, false_and, if_false, add_zero, sub_zero]
    rw [hown hdl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg]
    simp only [Option.map_some, Option.getD_some]
    rw [← curve_fst ok ht b H.l.party H.own, ← curve_fst ok ht b H.l.party o, hok]
  · have hne : (allParties H.l.task)[k] ≠ H.l.party := by
      rw [← hseat]; intro e; exact hkme ((List.Nodup.getElem_inj_iff hA).1 e)
    have hpk := pts_partner ht hkA hkD hne
    simp only [hne, if_false, hkme, ne_eq, not_false_eq_true, true_and]
    by_cases hdk : dealsOf H.l.task b x.place.val k = true
    · have hu : H.l.task.Unseeded b (allParties H.l.task)[k] H.l.party := hseat ▸ (pts_dealsOf_iff ok ht b hme hkA).1 hdk
      simp only [hdk, if_true, Bool.not_true, Bool.false_eq_true, if_false, add_zero, hu, Prod.fst_sub, Pi.sub_apply]
      have e1 : (readVals 44 (receivedBytes x.place.val (dealsOf H.l.task b x.place.val) (dealSize H.l.task b) (dealStart H.l.task b Moulin.P)
          (dealLength H.l.task b Moulin.P) (bytesOf (privateForms H.l.task H.l.party) fs i private') k) : List (ZMod Moulin.P)).getD
          (n / H.l.task.width) 0 = (o.received b (allParties H.l.task)[k] (n / H.l.task.width)).1 := by
        have hsrc : (allParties H.l.task)[k] ∈ (Field.deal b).sources H.l.task H.l.party := by
          rw [pts_deal_sources]; simp [List.mem_filter, (dealersEnd_parties ht hkA).1 hkD, hu]
        rw [hoh _ hsrc]
        have hidx := pts_idx_sources ok ht b hme hkD hdk
        rw [hseat] at hidx
        rw [hidx]
        have hsb : sentBefore x.place.val (dealsOf H.l.task b x.place.val) k <
            ((Field.deal b).sources H.l.task H.l.party).length := by
          rw [← hidx]; exact List.idxOf_lt_length_of_mem hsrc
        rw [pts_fieldForms_deal _ _ fs i b hfi, pieceAt_replicate _ _ _ hsb]
        have hsl : dealStart H.l.task b Moulin.P + dealLength H.l.task b Moulin.P ≤ dealSize H.l.task b := by
          unfold dealStart dealLength dealSize dealForm dealCount Form.size
          simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_eq_false hqP.symm]; omega
        rw [pts_received_bytes H.l.task b Moulin.P _ _ _ k hsl]
        have hbl := pts_bytes_length H.l.task H.l.party fs i hi b hfi private' hp
        have hd : dealSize H.l.task b ≤
            ((List.drop (sentBefore x.place.val (dealsOf H.l.task b x.place.val) k * dealSize H.l.task b)
              (bytesOf (privateForms H.l.task H.l.party) fs i private')).take (dealSize H.l.task b)).length := by
          rw [List.length_take, List.length_drop, hbl]
          have := Nat.mul_le_mul_right (dealSize H.l.task b) (show _ + 1 ≤ _ from hsb)
          rw [Nat.succ_mul] at this; omega
        exact pts_read_vector_p H.l.task b _ hd hg
      have e2 : dealDraw H "deal" b Moulin.P k (n / H.l.task.width) = (nth ((o.streams (allParties H.l.task)[k]).2 (Use.deal b)) (n / H.l.task.width)).1 := by
        rw [hok, nth, dif_pos hg']
        have e := (hk _ hpk (.deal b) (by simp) ⟨n / H.l.task.width, hg'⟩).2
        simp only [show (Use.deal b = Use.point b) = False by simp, if_false] at e
        rw [e]
        unfold dealDraw
        rw [placeParty_eq _ hkA, show (Moulin.P == q) = false by simp [hqP.symm]]
      rw [e1, e2]
    · have hu : ¬ H.l.task.Unseeded b (allParties H.l.task)[k] H.l.party := fun u =>
        hdk ((pts_dealsOf_iff ok ht b hme hkA).2 (hseat ▸ u))
      have hdk' : dealsOf H.l.task b x.place.val k = false := by simpa using hdk
      simp only [hdk', Bool.false_eq_true, if_false, Bool.not_false, if_true, zero_add, sub_zero, hu]
      rw [hok, nth, dif_pos hg']
      have e := (hk _ hpk (.point b) (by simp) ⟨n / H.l.task.width, hg'⟩).2
      simp only [if_true] at e
      rw [e]
      unfold dealDraw
      rw [placeParty_eq _ hkA, show (Moulin.P == q) = false by simp [hqP.symm]]

theorem pts_points_game_q (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    {b : Bool} (hk : DealKeys H b) {fs : List (MoulinMajority.Field G)} {private' : Bytes}
    (hp : PrivateFits H.l.task H.l.party fs private') (i : ℕ) (hi : i < fs.length) (hfi : fs[i]? = some (.deal b))
    (o : PartyState G) (hok : o.streams = H.own.streams)
    (hoh : ∀ d ∈ (Field.deal b).sources H.l.task H.l.party,
      o.received b d = MoulinMajority.unpack (dealForm H.l.task b) (pieceAt (fieldForms (privateForms H.l.task H.l.party) fs i)
        (((Field.deal b).sources H.l.task H.l.party).idxOf d) (bytesOf (privateForms H.l.task H.l.party) fs i private')))
    (hrecv : H.l.party ∈ H.l.task.holders b) (hg21 : ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21) (ownP : List field.Fq)
    (hown : H.l.party ∈ H.l.task.dealers → ownP.map fqLaws.val = (List.range (ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width)).map
      fun g => (H.own.curve H.l.task H.l.party b (G.point H.l.party) g).2) :
    dealPointsL fqLaws H b 23 x.place.val (bytesOf (privateForms H.l.task H.l.party) fs i private') ownP =
      (List.range (H.l.task.plan.count H.l.task b).2).map fun n => (H.l.task.plan.points H.l.task H.l.party o b n).2 := by
  obtain ⟨hme, hseat⟩ := place_party hx.place
  have hw0 := width_pos ok ht
  have hqP : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have hdc : dealCount H.l.task b q = (H.l.task.plan.count H.l.task b).2 := by simp [dealCount, hqP]
  apply List.ext_getElem (by simp [dealPointsL, hdc])
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [dealPointsL, List.getElem_map, List.getElem_range]
  rw [Plan.points, if_pos hrecv, outputs_snd, if_pos h2, ← pts_sum_dealers ok ht _ H.l.party]
  refine Finset.sum_congr rfl fun k hkr => ?_
  congr 1
  have hA := allParties_nodup ht
  have hkD : k < dealersEnd H.l.task := Finset.mem_range.1 hkr
  have hkA : k < (allParties H.l.task).length := by have := dealersEnd_le H.l.task; simp [allParties] at *; omega
  have hg : n / H.l.task.width < ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width := by
    rw [Nat.div_lt_iff_lt_mul hw0]; have := pts_le_mul_per (H.l.task.plan.count H.l.task b).2 H.l.task.width hw0
    rw [Nat.mul_comm] at this; omega
  have hg' : n / H.l.task.width < 2 ^ 21 := lt_of_lt_of_le hg hg21
  rw [placeParty_eq _ hkA]
  unfold heldFin heldRow
  by_cases hkme : k = x.place.val
  · subst hkme
    have hdl : H.l.party ∈ H.l.task.dealers := hseat ▸ (dealersEnd_parties ht hme).1 hkD
    have hdk : dealsOf H.l.task b x.place.val x.place.val = false := by simp [dealsOf]
    simp only [hseat, if_true, hdk, ne_eq, not_true_eq_false, false_and, if_false, add_zero, sub_zero]
    rw [hown hdl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg]
    simp only [Option.map_some, Option.getD_some]
    rw [← curve_snd ok ht b H.l.party H.own, ← curve_snd ok ht b H.l.party o, hok]
  · have hne : (allParties H.l.task)[k] ≠ H.l.party := by
      rw [← hseat]; intro e; exact hkme ((List.Nodup.getElem_inj_iff hA).1 e)
    have hpk := pts_partner ht hkA hkD hne
    simp only [hne, if_false, hkme, ne_eq, not_false_eq_true, true_and]
    by_cases hdk : dealsOf H.l.task b x.place.val k = true
    · have hu : H.l.task.Unseeded b (allParties H.l.task)[k] H.l.party := hseat ▸ (pts_dealsOf_iff ok ht b hme hkA).1 hdk
      simp only [hdk, if_true, Bool.not_true, Bool.false_eq_true, if_false, add_zero, hu, Prod.fst_sub, Pi.sub_apply]
      have e1 : (readVals 23 (receivedBytes x.place.val (dealsOf H.l.task b x.place.val) (dealSize H.l.task b) (dealStart H.l.task b q)
          (dealLength H.l.task b q) (bytesOf (privateForms H.l.task H.l.party) fs i private') k) : List (ZMod q)).getD
          (n / H.l.task.width) 0 = (o.received b (allParties H.l.task)[k] (n / H.l.task.width)).2 := by
        have hsrc : (allParties H.l.task)[k] ∈ (Field.deal b).sources H.l.task H.l.party := by
          rw [pts_deal_sources]; simp [List.mem_filter, (dealersEnd_parties ht hkA).1 hkD, hu]
        rw [hoh _ hsrc]
        have hidx := pts_idx_sources ok ht b hme hkD hdk
        rw [hseat] at hidx
        rw [hidx]
        have hsb : sentBefore x.place.val (dealsOf H.l.task b x.place.val) k <
            ((Field.deal b).sources H.l.task H.l.party).length := by
          rw [← hidx]; exact List.idxOf_lt_length_of_mem hsrc
        rw [pts_fieldForms_deal _ _ fs i b hfi, pieceAt_replicate _ _ _ hsb]
        have hsl : dealStart H.l.task b q + dealLength H.l.task b q ≤ dealSize H.l.task b := by
          unfold dealStart dealLength dealSize dealForm dealCount Form.size
          simp only [hqP, if_false, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_true]; omega
        rw [pts_received_bytes H.l.task b q _ _ _ k hsl]
        have hbl := pts_bytes_length H.l.task H.l.party fs i hi b hfi private' hp
        have hd : dealSize H.l.task b ≤
            ((List.drop (sentBefore x.place.val (dealsOf H.l.task b x.place.val) k * dealSize H.l.task b)
              (bytesOf (privateForms H.l.task H.l.party) fs i private')).take (dealSize H.l.task b)).length := by
          rw [List.length_take, List.length_drop, hbl]
          have := Nat.mul_le_mul_right (dealSize H.l.task b) (show _ + 1 ≤ _ from hsb)
          rw [Nat.succ_mul] at this; omega
        exact pts_read_vector_q H.l.task b _ hd hg
      have e2 : dealDraw H "deal" b q k (n / H.l.task.width) = (nth ((o.streams (allParties H.l.task)[k]).2 (Use.deal b)) (n / H.l.task.width)).2 := by
        rw [hok, nth, dif_pos hg']
        have e := (hk _ hpk (.deal b) (by simp) ⟨n / H.l.task.width, hg'⟩).2
        simp only [show (Use.deal b = Use.point b) = False by simp, if_false] at e
        rw [e]
        unfold dealDraw
        rw [placeParty_eq _ hkA, show (q == q) = true by simp]
      rw [e1, e2]; rfl
    · have hu : ¬ H.l.task.Unseeded b (allParties H.l.task)[k] H.l.party := fun u =>
        hdk ((pts_dealsOf_iff ok ht b hme hkA).2 (hseat ▸ u))
      have hdk' : dealsOf H.l.task b x.place.val k = false := by simpa using hdk
      simp only [hdk', Bool.false_eq_true, if_false, Bool.not_false, if_true, zero_add, sub_zero, hu]
      rw [hok, nth, dif_pos hg']
      have e := (hk _ hpk (.point b) (by simp) ⟨n / H.l.task.width, hg'⟩).2
      simp only [if_true] at e
      rw [e]
      unfold dealDraw
      rw [placeParty_eq _ hkA, show (q == q) = true by simp]

end Refine.MoulinMajorityFull
