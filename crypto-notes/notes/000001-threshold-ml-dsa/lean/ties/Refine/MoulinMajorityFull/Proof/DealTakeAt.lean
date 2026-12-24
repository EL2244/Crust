import Refine.MoulinMajorityFull.Proof.DealTakeEntries
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.Landed
open Common Moulin MoulinMajority MoulinMajority.Check
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem deal_take_at_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage}
    (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task)
    (hnp : NewPoints H.l.task) {d : engine.deal.Deal} {b : Bool} (hd : DealIs d H.l.task b) (hu : DealUnspent H b)
    (hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party)
    (hrun : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (own : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq))
    (hown : x.place.val < dealersEnd H.l.task →
      ((show alloc.vec.Vec field.Fp from own.1).val.length = ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ∧
        Goods fpLaws (show alloc.vec.Vec field.Fp from own.1).val) ∧
      ((show alloc.vec.Vec field.Fq from own.2).val.length = ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from own.2).val))
    {landed : Received} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}
    (hL : LandedIs landed H.l.task n kept fs common private') (hj : (allParties H.l.task)[landed.place.val]? = some H.l.party)
    (hp : PrivateFits H.l.task H.l.party fs private') (i : Usize) (hi : i.val < fs.length) (hfi : fs[i.val] = .deal b)
    (hgot : ∀ m ∈ [Moulin.P, q], ∀ k < dealersEnd H.l.task, k ≠ x.place.val → dealsOf H.l.task b x.place.val k →
      dealSize H.l.task b * sentBefore x.place.val (dealsOf H.l.task b x.place.val) k + dealStart H.l.task b m +
        dealLength H.l.task b m ≤ (bytesOf (privateForms H.l.task H.l.party) fs i.val private').length)
    (room : Usize) (hroom : (H.l.task.plan.count H.l.task b).1 + room.val ≤ Usize.max)
    (hcap : (H.l.task.plan.count H.l.task b).1 ≤ 4194302 ∧ (H.l.task.plan.count H.l.task b).2 ≤ 4194302) :
    d.take_at x own landed i room ⦃ p =>
      let got := bytesOf (privateForms H.l.task H.l.party) fs i.val private'
      (inSide H.l.task (dealSide H.l.task b) x.place.val →
        Goods fpLaws (show alloc.vec.Vec field.Fp from p.1).val ∧
        (show alloc.vec.Vec field.Fp from p.1).val.map fpLaws.val =
          dealPointsL fpLaws H b 44 x.place.val got (show alloc.vec.Vec field.Fp from own.1).val ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from p.2).val ∧
        (show alloc.vec.Vec field.Fq from p.2).val.map fqLaws.val =
          dealPointsL fqLaws H b 23 x.place.val got (show alloc.vec.Vec field.Fq from own.2).val) ∧
      (¬ inSide H.l.task (dealSide H.l.task b) x.place.val →
        (show alloc.vec.Vec field.Fp from p.1).val = [] ∧ (show alloc.vec.Vec field.Fq from p.2).val = []) ⦄ := by
  unfold engine.deal.Deal.take_at
  step with landed_field_spec hL i hi as ⟨fld, hf1, hf2⟩
  rw [hfi] at hf2
  have hform : List.Forall₂ VecIs fld.entry.deref.val (dealForm H.l.task b) := by
    simpa [alloc.vec.Vec.deref, VecsAre] using hf2.2.2.2.1
  step with landed_private_spec hL hj hp i hi as ⟨s1, hs1⟩
  have hgot' : ∀ m ∈ [Moulin.P, q], ∀ k < dealersEnd H.l.task, k ≠ x.place.val → dealsOf H.l.task b x.place.val k →
      dealSize H.l.task b * sentBefore x.place.val (dealsOf H.l.task b x.place.val) k + dealStart H.l.task b m +
        dealLength H.l.task b m ≤ s1.val.length := by
    intro m hm k hk hne hdk
    have := hgot m hm k hk hne hdk
    rw [← hs1] at this; simpa [Rust.bytes] using this
  refine spec_mono (deal_take_entries_spec ok f hx hl hn ht hs hnp hd hu hpart hrun own hown fld.entry.deref hform s1
    hgot' room hroom hcap) fun p hp => ?_
  rw [hs1] at hp; exact hp

def TakeIs (H : Here G) (b : Bool) (me : ℕ) (got : Bytes) (ownP : List field.Fp) (ownQ : List field.Fq)
    (pP : List field.Fp) (pQ : List field.Fq) : Prop :=
  (inSide H.l.task (dealSide H.l.task b) me → Goods fpLaws pP ∧ pP.map fpLaws.val = dealPointsL fpLaws H b 44 me got ownP ∧
    Goods fqLaws pQ ∧ pQ.map fqLaws.val = dealPointsL fqLaws H b 23 me got ownQ) ∧
  (¬ inSide H.l.task (dealSide H.l.task b) me → pP = [] ∧ pQ = [])

theorem dealt_take_at_code_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage}
    (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task)
    (hnp : NewPoints H.l.task) {ds : dealt.Deals} (hds : DealsAre ds H.l.task) (hu : ∀ b, DealUnspent H b)
    (hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party)
    (hrun : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (own : (secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)) ×
      (secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)))
    (hown : ∀ b : Bool, let w := if b then own.2 else own.1
      x.place.val < dealersEnd H.l.task →
      ((show alloc.vec.Vec field.Fp from w.1).val.length = ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ∧
        Goods fpLaws (show alloc.vec.Vec field.Fp from w.1).val) ∧
      ((show alloc.vec.Vec field.Fq from w.2).val.length = ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from w.2).val))
    {landed : Received} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}
    (hL : LandedIs landed H.l.task n kept fs common private') (hj : (allParties H.l.task)[landed.place.val]? = some H.l.party)
    (hp : PrivateFits H.l.task H.l.party fs private') (hfs : fs.take 2 = [.deal false, .deal true])
    (hgot : ∀ b : Bool, ∀ m ∈ [Moulin.P, q], ∀ k < dealersEnd H.l.task, k ≠ x.place.val → dealsOf H.l.task b x.place.val k →
      dealSize H.l.task b * sentBefore x.place.val (dealsOf H.l.task b x.place.val) k + dealStart H.l.task b m +
        dealLength H.l.task b m ≤ (bytesOf (privateForms H.l.task H.l.party) fs (if b then 1 else 0) private').length)
    (room : Usize) (hroom : (H.l.task.plan.count H.l.task false).1 + room.val ≤ Usize.max)
    (hcap : ∀ b, (H.l.task.plan.count H.l.task b).1 ≤ 4194302 ∧ (H.l.task.plan.count H.l.task b).2 ≤ 4194302) :
    ds.take_at x own landed room ⦃ P =>
      TakeIs H false x.place.val (bytesOf (privateForms H.l.task H.l.party) fs 0 private')
        (show alloc.vec.Vec field.Fp from own.1.1).val (show alloc.vec.Vec field.Fq from own.1.2).val
        (show alloc.vec.Vec field.Fp from P.plain).val (show alloc.vec.Vec field.Fq from P.plain_q).val ∧
      TakeIs H true x.place.val (bytesOf (privateForms H.l.task H.l.party) fs 1 private')
        (show alloc.vec.Vec field.Fp from own.2.1).val (show alloc.vec.Vec field.Fq from own.2.2).val
        (show alloc.vec.Vec field.Fp from P.kept).val (show alloc.vec.Vec field.Fq from P.kept_q).val ⦄ := by
  obtain ⟨d0, d1, hv, h0, h1⟩ := hds
  have hl2 : 2 ≤ fs.length := by
    have := congrArg List.length hfs; simp at this; omega
  have hf0 : fs[0] = .deal false := by
    have := congrArg (·[0]?) hfs; simp [List.getElem?_take] at this; rw [List.getElem?_eq_getElem (by omega)] at this; simpa using this
  have hf1 : fs[1] = .deal true := by
    have := congrArg (·[1]?) hfs; simp [List.getElem?_take] at this; rw [List.getElem?_eq_getElem (by omega)] at this; simpa using this
  obtain ⟨plain, kept'⟩ := own
  unfold dealt.Deals.take_at
  have hl' : ds.length = 2 := by simp [hv]
  refine spec_bind (Array.index_usize_spec ds 0#usize (by simp [hl'])) ?_
  rintro _ rfl
  rw [show ds.val[(0#usize).val] = d0 by simp [hv]]
  step with deal_take_at_spec ok f hx hl hn ht hs hnp h0 (hu false) hpart hrun plain (hown false) hL hj hp 0#usize
    (by simp; omega) hf0 (hgot false) room hroom (hcap false) as ⟨p1, hp1a, hp1b⟩
  refine spec_bind (Array.index_usize_spec ds 1#usize (by simp [hl'])) ?_
  rintro _ rfl
  rw [show ds.val[(1#usize).val] = d1 by simp [hv]]
  step with deal_take_at_spec ok f hx hl hn ht hs hnp h1 (hu true) hpart hrun kept' (hown true) hL hj hp 1#usize
    (by simp; omega) hf1 (hgot true) 0#usize (by have := (hcap true).1; scalar_tac) (hcap true) as ⟨p2, hp2a, hp2b⟩
  exact ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩
end Refine.MoulinMajorityFull
