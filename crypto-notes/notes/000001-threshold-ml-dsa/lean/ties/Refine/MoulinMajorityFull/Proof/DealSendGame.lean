import Refine.MoulinMajorityFull.Proof.DealSendBytes
import Refine.MoulinMajorityFull.Proof.DealSendRun
import Refine.MoulinMajorityFull.Proof.LinkFormGives
open _root_.Rust MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem deal_send_none {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (hs : Small H.l.task)
    (d : engine.deal.Deal) (hndl : ¬ x.place.val < dealersEnd H.l.task) :
    d.send x ⦃ r => r.1.1.val = [] ∧ r.1.2.val = [] ∧ r.2.val = [] ⦄ := by
  unfold engine.deal.Deal.send
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_is_dealer_spec hx.group hs x.place as ⟨bd, hbd⟩
  rw [if_neg (by rw [hbd]; simpa using hndl)]
  simp [secret.Secret.new, alloc.vec.Vec.new]

set_option maxHeartbeats 1000000 in
theorem deal_send_game (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task) (hnp : NewPoints H.l.task)
    {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (hdealer : x.place.val < dealersEnd H.l.task)
    (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (hk : DealKeys H b) (hu : DealUnspent H b)
    (hc21 : ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧ ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21)
    (h64 : System.Platform.numBits = 64) :
    d.send x ⦃ r => let t := H.l.task; let i := H.l.party; let o := H.own
      let at0 : ℕ := if i ∈ t.holders b then G.point i else 0
      r.1.1.val.map fpLaws.val = (List.range (ceilDiv (t.plan.count t b).1 t.width)).map (fun g => (o.curve t i b at0 g).1) ∧
      r.1.2.val.map fqLaws.val = (List.range (ceilDiv (t.plan.count t b).2 t.width)).map (fun g => (o.curve t i b at0 g).2) ∧
      (∀ a ∈ r.1.1.val, fpLaws.good a) ∧ (∀ a ∈ r.1.2.val, fqLaws.good a) ∧
      Yields X.toTables (H.entry (dealBody t i o) (.deal b)) (bytes r.2.val) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  refine spec_mono (deal_send_code ok f hx hl hn ht hs hnp hd hdealer hr64 hu hc21 h64) ?_
  rintro r ⟨RP, RQ, hlP, hlQ, hRP, hRQ, hown1, hown2, hg1, hg2, hbytes⟩
  have hmem := fun {j} (hj : j ∈ sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1
      (placesOf H.l.task (dealSide H.l.task b)).2) => sentOf_mem ok ht b hpl hj
  have hsentF : ∀ j ∈ sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1 (placesOf H.l.task (dealSide H.l.task b)).2,
      j < (allParties H.l.task).length ∧ j ≠ x.place.val := fun j hj => ⟨(hmem hj).1, (hmem hj).2.1⟩
  have hUns : ∀ j ∈ sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1 (placesOf H.l.task (dealSide H.l.task b)).2,
      H.l.task.Unseeded b H.l.party (placeParty H.l.task j H.l.party) := fun j hj => by
    have := (hmem hj).2.2; rw [hseat] at this; exact this
  have he0 : (if (placesOf H.l.task (dealSide H.l.task b)).1 ≤ x.place.val ∧ x.place.val < (placesOf H.l.task (dealSide H.l.task b)).2
      then G.point H.l.party else 0) = if H.l.party ∈ H.l.task.holders b then G.point H.l.party else 0 := by
    have e := inSide_iff ht (dealSide H.l.task b) hpl
    rw [dealSide_parties, hseat] at e
    unfold inSide at e
    by_cases h : H.l.party ∈ H.l.task.holders b
    · rw [if_pos (e.2 h), if_pos h]
    · rw [if_neg (fun h' => h (e.1 h')), if_neg h]
  rw [he0] at hRP hRQ
  have hn1 := hsentF
  refine ⟨?_, ?_, hg1, hg2, ?_⟩
  · rw [hown1]
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]; unfold rowOf
      rw [List.length_take, List.length_drop, hlP, Nat.mul_zero, Nat.sub_zero]
      exact Nat.min_eq_left (Nat.le_mul_of_pos_right _ (by omega))
    · intro g h1 h2
      have hg : g < ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width := by rw [List.length_map, List.length_range] at h2; exact h2
      rw [List.getElem_map, List.getElem_range]
      have e := hRP 0 (by omega) g hg
      rw [rowVal_fst ok hx ht hdealer hk _ hsentF _ 0 g (by omega) (lt_of_lt_of_le hg hc21.1), if_pos rfl, add_zero,
        Nat.mul_zero, Nat.zero_add, List.getD_cons_zero] at e
      rw [← List.getD_eq_getElem _ 0 h1]
      have er : ∀ {α : Type} (c : ℕ) (l : List α) (z : α), g < c → (rowOf c 0 l).getD g z = l.getD g z := by
        intro α c l z hgc; unfold rowOf; rw [Nat.mul_zero, List.drop_zero, List.getD_eq_getElem?_getD,
          List.getElem?_take, if_pos hgc, ← List.getD_eq_getElem?_getD]
      rw [er _ _ _ hg, e]
  · rw [hown2]
    apply List.ext_getElem
    · rw [List.length_map, List.length_range]; unfold rowOf
      rw [List.length_take, List.length_drop, hlQ, Nat.mul_zero, Nat.sub_zero]
      exact Nat.min_eq_left (Nat.le_mul_of_pos_right _ (by omega))
    · intro g h1 h2
      have hg : g < ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width := by rw [List.length_map, List.length_range] at h2; exact h2
      rw [List.getElem_map, List.getElem_range]
      have e := hRQ 0 (by omega) g hg
      rw [rowVal_snd ok hx ht hdealer hk _ hsentF _ 0 g (by omega) (lt_of_lt_of_le hg hc21.2), if_pos rfl, add_zero,
        Nat.mul_zero, Nat.zero_add, List.getD_cons_zero] at e
      rw [← List.getD_eq_getElem _ 0 h1]
      have er : ∀ {α : Type} (c : ℕ) (l : List α) (z : α), g < c → (rowOf c 0 l).getD g z = l.getD g z := by
        intro α c l z hgc; unfold rowOf; rw [Nat.mul_zero, List.drop_zero, List.getD_eq_getElem?_getD,
          List.getElem?_take, if_pos hgc, ← List.getD_eq_getElem?_getD]
      rw [er _ _ _ hg, e]
  · have hb : bytes r.2.val = ((Field.deal b).targets H.l.task H.l.party).flatMap (fun j =>
        MoulinMajority.pack (dealForm H.l.task b) (H.l.task.plan.entry H.l.task H.l.party H.own b j)) := by
      rw [hbytes]
      rw [List.flatMap_congr (g := fun k => MoulinMajority.pack (dealForm H.l.task b) (H.l.task.plan.entry H.l.task H.l.party H.own b
          (placeParty H.l.task ((sentOf H.l.task b x.place.val (placesOf H.l.task (dealSide H.l.task b)).1
            (placesOf H.l.task (dealSide H.l.task b)).2).getD (k - 1) 0) H.l.party))) (fun k hkk => by
          simp only [List.mem_range'_1] at hkk
          exact row_bytes_entry ok hx ht hdealer hk _ hsentF hUns _ hc21 RP RQ hlP hlQ hRP hRQ k hkk.1 (by omega))]
      rw [flatMap_rows _ (fun j => MoulinMajority.pack (dealForm H.l.task b) (H.l.task.plan.entry H.l.task H.l.party H.own b (placeParty H.l.task j H.l.party))),
        ]
      have e2 := sentOf_targets ok ht b hpl hdealer
      rw [hseat] at e2
      rw [← e2, List.flatMap_map]
    rw [hb]
    unfold Here.entry
    exact gives_pure (X := X.toTables) _
end Refine.MoulinMajorityFull
