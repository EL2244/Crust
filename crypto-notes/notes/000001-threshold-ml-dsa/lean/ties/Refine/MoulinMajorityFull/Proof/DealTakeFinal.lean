import Refine.MoulinMajorityFull.Proof.DealSend
import Refine.MoulinMajorityFull.Proof.DealTakeAt
import Refine.MoulinMajorityFull.Proof.DealTakeGame2
open Common MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def receivedVals (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) (i k : ℕ) (b : Bool) (private' : Bytes) : Vals :=
  MoulinMajority.unpack (dealForm t b) (pieceAt (fieldForms (privateForms t j) fs i) k (bytesOf (privateForms t j) fs i private'))

structure ReceivedIs (o : PartyState G) (H : Here G) (fs : List (MoulinMajority.Field G)) (private' : Bytes) : Prop where
  (keys : o.streams = H.own.streams)
  (received : ∀ b : Bool, ∀ d ∈ (Field.deal b).sources H.l.task H.l.party,
    o.received b d = receivedVals H.l.task H.l.party fs (if b then 1 else 0) (((Field.deal b).sources H.l.task H.l.party).idxOf d) b private')

@[step] theorem dealt_take_at_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task)
    (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hs : Small H.l.task) (hnp : NewPoints H.l.task)
    {ds : dealt.Deals} (hd : DealsAre ds H.l.task) (hk : ∀ b, DealKeys H b) (hu : ∀ b, DealUnspent H b)
    {landed : link.received.Received} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}
    (hL : LandedIs landed H.l.task n kept fs common private') (hfs : fs.take 2 = [.deal false, .deal true])
    (hpl : landed.place = x.place) (hp : PrivateFits H.l.task H.l.party fs private')
    (o : PartyState G) (ho : ReceivedIs o H fs private')
    (own : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))) ×
      ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))))
    (hown : H.l.party ∈ H.l.task.dealers → ∀ b : Bool, let w := if b then own.2 else own.1
      w.1.val.map fpLaws.val = (List.range (ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width)).map
        (fun g => (H.own.curve H.l.task H.l.party b (if H.l.party ∈ H.l.task.holders b then G.point H.l.party else 0) g).1) ∧
      w.2.val.map fqLaws.val = (List.range (ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width)).map
        (fun g => (H.own.curve H.l.task H.l.party b (if H.l.party ∈ H.l.task.holders b then G.point H.l.party else 0) g).2) ∧
      (∀ y ∈ w.1.val, fpLaws.good y) ∧ (∀ y ∈ w.2.val, fqLaws.good y))
    (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hcap : ∀ b, (H.l.task.plan.count H.l.task b).1 ≤ 4194302 ∧ (H.l.task.plan.count H.l.task b).2 ≤ 4194302)
    (room : Usize) (hroom : (H.l.task.plan.count H.l.task false).1 + room.val ≤ Usize.max) :
    ds.take_at x own landed room ⦃ p => let t := H.l.task; let i := H.l.party
      (i ∈ t.holders false →
        p.plain.val.map fpLaws.val = (List.range (t.plan.count t false).1).map (fun k => (t.plan.points t i o false k).1) ∧
        p.plain_q.val.map fqLaws.val = (List.range (t.plan.count t false).2).map (fun k => (t.plan.points t i o false k).2)) ∧
      (i ∈ t.holders true →
        p.kept.val.map fpLaws.val = (List.range (t.plan.count t true).1).map (fun k => (t.plan.points t i o true k).1) ∧
        p.kept_q.val.map fqLaws.val = (List.range (t.plan.count t true).2).map (fun k => (t.plan.points t i o true k).2)) ∧
      (i ∉ t.holders false → p.plain.val = [] ∧ p.plain_q.val = []) ∧ (i ∉ t.holders true → p.kept.val = [] ∧ p.kept_q.val = []) ∧
      (∀ y ∈ p.plain.val, fpLaws.good y) ∧ (∀ y ∈ p.plain_q.val, fqLaws.good y) ∧
      (∀ y ∈ p.kept.val, fpLaws.good y) ∧ (∀ y ∈ p.kept_q.val, fqLaws.good y) ⦄ := by
  obtain ⟨hme, hseat⟩ := place_party hx.place
  have hA := allParties_nodup ht
  have hw2 := pts_width_two ok ht
  have hj' : (allParties H.l.task)[landed.place.val]? = some H.l.party := by
    rw [hpl, List.getElem?_eq_getElem hme, hseat]
  have hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party := by
    intro k hk hne
    have hkA : k < (allParties H.l.task).length := by have := dealersEnd_le H.l.task; simp [allParties] at *; omega
    rw [placeParty_eq _ hkA]
    exact pts_partner ht hkA hk (by rw [← hseat]; intro e; exact hne ((List.Nodup.getElem_inj_iff hA).1 e))
  have hdl : x.place.val < dealersEnd H.l.task ↔ H.l.party ∈ H.l.task.dealers := by
    rw [← hseat]; exact dealersEnd_parties ht hme
  have hown' : ∀ b : Bool, let w := if b then own.2 else own.1
      x.place.val < dealersEnd H.l.task →
      ((show alloc.vec.Vec field.Fp from w.1).val.length = ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ∧
        Goods fpLaws (show alloc.vec.Vec field.Fp from w.1).val) ∧
      ((show alloc.vec.Vec field.Fq from w.2).val.length = ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from w.2).val) := by
    intro b w h
    obtain ⟨a1, a2, a3, a4⟩ := hown (hdl.1 h) b
    have l1 := congrArg List.length a1; have l2 := congrArg List.length a2
    simp only [List.length_map, List.length_range] at l1 l2
    exact ⟨⟨l1, a3⟩, ⟨l2, a4⟩⟩
  have hfi : ∀ b : Bool, fs[if b then 1 else 0]? = some (.deal b) := by
    intro b
    have := congrArg (·[if b then 1 else 0]?) hfs
    cases b <;> simpa [List.getElem?_take] using this
  have hfl : 2 ≤ fs.length := by have := congrArg List.length hfs; simp at this; omega
  have hqP : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have hgot : ∀ b : Bool, ∀ m ∈ [Moulin.P, q], ∀ k < dealersEnd H.l.task, k ≠ x.place.val → dealsOf H.l.task b x.place.val k →
      dealSize H.l.task b * sentBefore x.place.val (dealsOf H.l.task b x.place.val) k + dealStart H.l.task b m +
        dealLength H.l.task b m ≤ (bytesOf (privateForms H.l.task H.l.party) fs (if b then 1 else 0) private').length := by
    intro b m hm k hk _ hdk
    have hkA : k < (allParties H.l.task).length := by have := dealersEnd_le H.l.task; simp [allParties] at *; omega
    rw [pts_bytes_length H.l.task H.l.party fs _ (by split <;> omega) b (hfi b) private' hp]
    have hu : H.l.task.Unseeded b (allParties H.l.task)[k] H.l.party := hseat ▸ (pts_dealsOf_iff ok ht b hme hkA).1 hdk
    have hsrc : (allParties H.l.task)[k] ∈ (Field.deal b).sources H.l.task H.l.party := by
      rw [pts_deal_sources]; simp [List.mem_filter, (dealersEnd_parties ht hkA).1 hk, hu]
    have hidx := pts_idx_sources ok ht b hme hk hdk
    rw [hseat] at hidx
    have hsb : sentBefore x.place.val (dealsOf H.l.task b x.place.val) k < ((Field.deal b).sources H.l.task H.l.party).length := by
      rw [← hidx]; exact List.idxOf_lt_length_of_mem hsrc
    have hsl : dealStart H.l.task b m + dealLength H.l.task b m ≤ dealSize H.l.task b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      unfold dealStart dealLength dealSize dealForm dealCount Form.size
      rcases hm with rfl | rfl
      · simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_eq_false hqP.symm]; omega
      · simp only [hqP, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_true]; omega
    have h1 := Nat.mul_le_mul_right (dealSize H.l.task b) (show _ + 1 ≤ _ from hsb)
    rw [Nat.succ_mul] at h1; rw [Nat.mul_comm (dealSize H.l.task b)]; omega
  refine spec_mono (dealt_take_at_code_spec ok f hx hl hn ht hs hnp hd hu hpart hr64 own hown' hL hj' hp hfs hgot room
    hroom hcap) ?_
  rintro P ⟨⟨t0a, t0b⟩, ⟨t1a, t1b⟩⟩
  have hin : ∀ b, inSide H.l.task (dealSide H.l.task b) x.place.val ↔ H.l.party ∈ H.l.task.holders b := by
    intro b; rw [inSide_iff ht _ hme, dealSide_parties, hseat]
  have hg21 : ∀ b, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧ ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21 :=
    fun b => ⟨(pts_per_small (hcap b).1 hw2).trans (by norm_num), (pts_per_small (hcap b).2 hw2).trans (by norm_num)⟩
  have hgame : ∀ b : Bool, H.l.party ∈ H.l.task.holders b → ∀ (w : (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))),
      w = (if b then own.2 else own.1) →
      dealPointsL fpLaws H b 44 x.place.val (bytesOf (privateForms H.l.task H.l.party) fs (if b then 1 else 0) private')
        (show alloc.vec.Vec field.Fp from w.1).val =
        (List.range (H.l.task.plan.count H.l.task b).1).map (fun k => (H.l.task.plan.points H.l.task H.l.party o b k).1) ∧
      dealPointsL fqLaws H b 23 x.place.val (bytesOf (privateForms H.l.task H.l.party) fs (if b then 1 else 0) private')
        (show alloc.vec.Vec field.Fq from w.2).val =
        (List.range (H.l.task.plan.count H.l.task b).2).map (fun k => (H.l.task.plan.points H.l.task H.l.party o b k).2) := by
    intro b hr w hw
    have hi' : (if b then 1 else 0) < fs.length := by split <;> omega
    refine ⟨pts_points_game_p ok hx ht (hk b) hp _ hi' (hfi b) o ho.keys (ho.received b) hr (hg21 b).1 _ fun hdl => ?_,
      pts_points_game_q ok hx ht (hk b) hp _ hi' (hfi b) o ho.keys (ho.received b) hr (hg21 b).2 _ fun hdl => ?_⟩
    · have := (hown hdl b).1; rw [if_pos hr] at this; rw [hw]; exact this
    · have := (hown hdl b).2.1; rw [if_pos hr] at this; rw [hw]; exact this
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => t0b (fun h => hr ((hin false).1 h)),
    fun hr => t1b (fun h => hr ((hin true).1 h)), ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, e1, -, e2⟩ := t0a ((hin false).2 hr)
    obtain ⟨g1, g2⟩ := hgame false hr own.1 rfl
    exact ⟨e1.trans g1, e2.trans g2⟩
  · obtain ⟨-, e1, -, e2⟩ := t1a ((hin true).2 hr)
    obtain ⟨g1, g2⟩ := hgame true hr own.2 rfl
    exact ⟨e1.trans g1, e2.trans g2⟩
  · by_cases hr : H.l.party ∈ H.l.task.holders false
    · exact (t0a ((hin false).2 hr)).1
    · intro y hy; rw [(t0b fun h => hr ((hin false).1 h)).1] at hy; simp at hy
  · by_cases hr : H.l.party ∈ H.l.task.holders false
    · exact (t0a ((hin false).2 hr)).2.2.1
    · intro y hy; rw [(t0b fun h => hr ((hin false).1 h)).2] at hy; simp at hy
  · by_cases hr : H.l.party ∈ H.l.task.holders true
    · exact (t1a ((hin true).2 hr)).1
    · intro y hy; rw [(t1b fun h => hr ((hin true).1 h)).1] at hy; simp at hy
  · by_cases hr : H.l.party ∈ H.l.task.holders true
    · exact (t1a ((hin true).2 hr)).2.2.1
    · intro y hy; rw [(t1b fun h => hr ((hin true).1 h)).2] at hy; simp at hy

end Refine.MoulinMajorityFull
