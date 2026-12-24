import Refine.MoulinMajorityFull.Proof.DealSendGame
import Refine.MoulinMajorityFull.Proof.DealTotals
import Refine.MoulinMajorityFull.Proof.DealtSpec
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

@[step] theorem dealt_fields_spec (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hs : Small t) {ds : dealt.Deals}
    (hd : DealsAre ds t) {cr : quorum.Quorum} (hc : QuorumIs cr t) (n : ℕ) (kept : Bool) :
    ds.fields cr ⦃ fs => List.Forall₂ (FieldIs t n kept) fs.val [.deal false, .deal true] ⦄ := by
  obtain ⟨d0, d1, hv, h0, h1⟩ := hd
  unfold dealt.Deals.fields
  dsimp only
  have hl : ds.length = 2 := by simp [hv]
  refine spec_bind (Array.index_usize_spec ds 0#usize (by simp [hl])) ?_
  rintro _ rfl
  have x0 : ds.val[(0#usize).val] = d0 := by simp [hv]
  rw [x0]
  step with deal_field_spec ok ht hc hs h0 n kept as ⟨f0, hf0⟩
  step as ⟨w1, hw1⟩
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  refine spec_bind (Array.index_usize_spec ds 1#usize (by simp [hl])) ?_
  rintro _ rfl
  have x1 : ds.val[(1#usize).val] = d1 := by simp [hv]
  rw [x1]
  step with deal_field_spec ok ht hc hs h1 n kept as ⟨f1, hf1⟩
  step as ⟨w2, hw2⟩
  · simp [hw1, alloc.vec.Vec.with_capacity]; scalar_tac
  rw [hw2, hw1]
  simp only [alloc.vec.Vec.with_capacity]
  exact List.Forall₂.cons hf0 (List.Forall₂.cons hf1 List.Forall₂.nil)

omit X in
@[step] theorem dealt_room_spec (s : dealt.Sizes) (h : s.kept.val + 1 + s.made.val ≤ Usize.max) :
    s.room ⦃ r => r.val = s.kept.val + 1 + s.made.val ⦄ := by
  unfold dealt.Sizes.room
  step*

@[step] theorem dealt_send_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task) (hnp : NewPoints H.l.task)
    {ds : dealt.Deals} (hd : DealsAre ds H.l.task) (hk : ∀ b, DealKeys H b) (hu : ∀ b, DealUnspent H b)
    (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hc21 : ∀ b, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧ ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21)
    (h64 : System.Platform.numBits = 64) :
    ds.send x ⦃ r => let t := H.l.task; let i := H.l.party; let o := H.own
      let at0 (b : Bool) : ℕ := if i ∈ t.holders b then G.point i else 0
      let own := [r.1.1, r.1.2]
      r.2.val.length = 2 ∧
      (i ∈ t.dealers → ∀ b : Bool, let k := if b then 1 else 0
        (own[k]!).1.val.map fpLaws.val = (List.range (ceilDiv (t.plan.count t b).1 t.width)).map (fun g => (o.curve t i b (at0 b) g).1) ∧
        (own[k]!).2.val.map fqLaws.val = (List.range (ceilDiv (t.plan.count t b).2 t.width)).map (fun g => (o.curve t i b (at0 b) g).2) ∧
        (∀ x ∈ (own[k]!).1.val, fpLaws.good x) ∧ (∀ x ∈ (own[k]!).2.val, fqLaws.good x) ∧
        Yields X.toTables (H.entry (dealBody t i o) (.deal b)) (Rust.bytes (r.2.val[k]!).val)) ∧
      (i ∉ t.dealers → ∀ k < 2, (own[k]!).1.val = [] ∧ (own[k]!).2.val = [] ∧ (r.2.val[k]!).val = []) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  obtain ⟨d0, d1, hv, h0, h1⟩ := hd
  have hdl_iff : H.l.party ∈ H.l.task.dealers ↔ x.place.val < dealersEnd H.l.task := by
    rw [dealersEnd_parties ht hpl, hseat]
  have hl2 : ds.length = 2 := by simp [hv]
  unfold dealt.Deals.send
  refine spec_bind (Array.index_usize_spec ds 0#usize (by simp [hl2])) ?_
  rintro _ rfl
  have e0 : ds.val[(0#usize).val]'(by simp [hv]) = d0 := by simp [hv]
  have e1 : ds.val[(1#usize).val]'(by simp [hv]) = d1 := by simp [hv]
  rw [e0]
  by_cases hdl : x.place.val < dealersEnd H.l.task
  · step with deal_send_game ok f hx hl hn ht hs hnp h0 hdl hr64 (hk false) (hu false) (hc21 false) h64 as ⟨p0, a0, a1, a2, a3, a4⟩
    refine spec_bind (Array.index_usize_spec ds 1#usize (by simp [hl2])) ?_
    rintro _ rfl
    rw [e1]
    step with deal_send_game ok f hx hl hn ht hs hnp h1 hdl hr64 (hk true) (hu true) (hc21 true) h64 as ⟨p1, b0, b1, b2, b3, b4⟩
    obtain ⟨⟨pp0, pq0⟩, pb0⟩ := p0
    obtain ⟨⟨pp1, pq1⟩, pb1⟩ := p1
    step as ⟨v1, ev1⟩
    · simp [alloc.vec.Vec.with_capacity]; scalar_tac
    step as ⟨v2, ev2⟩
    · simp [ev1, alloc.vec.Vec.with_capacity]; scalar_tac
    have ev : v2.val = [pb0, pb1] := by rw [ev2, ev1]; simp [alloc.vec.Vec.with_capacity]
    refine ⟨by rw [ev]; rfl, fun _ b => ?_, fun h => absurd (hdl_iff.2 hdl) h⟩
    rw [ev]
    cases b
    · exact ⟨a0, a1, a2, a3, a4⟩
    · exact ⟨b0, b1, b2, b3, b4⟩
  · step with deal_send_none hx hs d0 hdl as ⟨p0, a0, a1, a2⟩
    refine spec_bind (Array.index_usize_spec ds 1#usize (by simp [hl2])) ?_
    rintro _ rfl
    rw [e1]
    step with deal_send_none hx hs d1 hdl as ⟨p1, b0, b1, b2⟩
    obtain ⟨⟨pp0, pq0⟩, pb0⟩ := p0
    obtain ⟨⟨pp1, pq1⟩, pb1⟩ := p1
    step as ⟨v1, ev1⟩
    · simp [alloc.vec.Vec.with_capacity]; scalar_tac
    step as ⟨v2, ev2⟩
    · simp [ev1, alloc.vec.Vec.with_capacity]; scalar_tac
    have ev : v2.val = [pb0, pb1] := by rw [ev2, ev1]; simp [alloc.vec.Vec.with_capacity]
    refine ⟨by rw [ev]; rfl, fun h => absurd (hdl_iff.1 h) hdl, fun _ k hk => ?_⟩
    rw [ev]
    interval_cases k
    · exact ⟨a0, a1, a2⟩
    · exact ⟨b0, b1, b2⟩

end Refine.MoulinMajorityFull
