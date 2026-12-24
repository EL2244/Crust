import Refine.MoulinMajorityFull.Proof.PackedDealRunKeys
import Refine.MoulinMajorityFull.Proof.PackedDealRunRows
open Common Rust Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

def arcOf (o : PartyState G) (from_me : Bool) (j : Party G) : PairStreams := if from_me then (o.streams j).1 else (o.streams j).2

theorem rows_keys_fst (ht : Ok t) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (htt : H.l.task = t) (hr64 : ∀ j ∈ t.partners H.l.party, (H.runs j).length = 64)
    (b sb from_me : Bool) (hk : DealKeys H b) (u : Use) (hu : u ∈ [Use.point b, Use.deal b]) {label : Str} {w : String}
    (hw' : w = if u = .point b then "point" else "deal") (hw : Spells label w) (nm : Slice U8)
    (hname : bytes nm.val = text (if b then "kept" else "plain")) (pairs : Slice (Array Usize 2#usize))
    (hp : pairs.val.map pairOf = pairsN 0 (placesOf t (rowSide sb)).2 x.place.val from_me)
    (D : Usize) (hD : D.val ≤ 2 ^ 21) (hbig : D.val * pairs.val.length ≤ Usize.max)
    (hU : ∀ j ∈ othersS t sb H.l.party,
      (runStream t H.runs H.l.party w (if from_me then H.l.party else j) (if from_me then j else H.l.party)
        (dealMore b false)).Unspent' Moulin.P 0 D.val) :
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar x label nm pairs D ⦃ r =>
      r.val.length = D.val * (othersS t sb H.l.party).length ∧ (∀ y ∈ r.val, FpOk y) ∧
      ∀ k (hk : k < (othersS t sb H.l.party).length), ∀ g < D.val,
        (r.val.map fpOf).getD (D.val * k + g) 0 = (nth (arcOf H.own from_me ((othersS t sb H.l.party)[k]) u) g).1 ⦄ := by
  have e1 : (Moulin.P == q) = false := by simp
  refine spec_mono (rows_spec fpLaws (.inl rfl) ht f hx hl hn htt hr64 b sb from_me hw nm hname pairs hp D hD hbig
    (fun j hj => by rw [e1]; exact hU j hj)) ?_
  rintro r ⟨r1, r2, r3⟩
  refine ⟨r1, r2, fun k hkl g hg => ?_⟩
  have hmem := List.getElem_mem hkl
  have hpart : (othersS t sb H.l.party)[k] ∈ H.l.task.partners H.l.party := htt ▸ others_partner ht sb hmem
  have kd := keys_draw hk u hu w hw' hpart (hg.trans_le hD)
  have := r3 k hkl g hg
  rw [e1] at this
  rw [show (r.val.map fpOf) = r.val.map fpLaws.val from rfl, this]
  cases from_me
  · simp only [Bool.false_eq_true, if_false, arcOf] at kd ⊢; rw [htt] at kd; exact kd.2.2.1
  · simp only [if_true, arcOf] at kd ⊢; rw [htt] at kd; exact kd.1
theorem rows_keys_snd (ht : Ok t) {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hl : s ≠ .committed) (hn : H.l.n ≠ 0) (htt : H.l.task = t) (hr64 : ∀ j ∈ t.partners H.l.party, (H.runs j).length = 64)
    (b sb from_me : Bool) (hk : DealKeys H b) (u : Use) (hu : u ∈ [Use.point b, Use.deal b]) {label : Str} {w : String}
    (hw' : w = if u = .point b then "point" else "deal") (hw : Spells label w) (nm : Slice U8)
    (hname : bytes nm.val = text (if b then "kept" else "plain")) (pairs : Slice (Array Usize 2#usize))
    (hp : pairs.val.map pairOf = pairsN 0 (placesOf t (rowSide sb)).2 x.place.val from_me)
    (D : Usize) (hD : D.val ≤ 2 ^ 21) (hbig : D.val * pairs.val.length ≤ Usize.max)
    (hU : ∀ j ∈ othersS t sb H.l.party,
      (runStream t H.runs H.l.party w (if from_me then H.l.party else j) (if from_me then j else H.l.party)
        (dealMore b true)).Unspent' q 0 D.val) :
    packed.deal.streams field.Fq.Insts.Moulin_majority_fullFieldScalar x label nm pairs D ⦃ r =>
      r.val.length = D.val * (othersS t sb H.l.party).length ∧ (∀ y ∈ r.val, FqOk y) ∧
      ∀ k (hk : k < (othersS t sb H.l.party).length), ∀ g < D.val,
        (r.val.map fqOf).getD (D.val * k + g) 0 = (nth (arcOf H.own from_me ((othersS t sb H.l.party)[k]) u) g).2 ⦄ := by
  have e1 : (q == q) = true := by simp
  refine spec_mono (rows_spec fqLaws (.inr rfl) ht f hx hl hn htt hr64 b sb from_me hw nm hname pairs hp D hD hbig
    (fun j hj => by rw [e1]; exact hU j hj)) ?_
  rintro r ⟨r1, r2, r3⟩
  refine ⟨r1, r2, fun k hkl g hg => ?_⟩
  have hmem := List.getElem_mem hkl
  have hpart : (othersS t sb H.l.party)[k] ∈ H.l.task.partners H.l.party := htt ▸ others_partner ht sb hmem
  have kd := keys_draw hk u hu w hw' hpart (hg.trans_le hD)
  have := r3 k hkl g hg
  rw [e1] at this
  rw [show (r.val.map fqOf) = r.val.map fqLaws.val from rfl, this]
  cases from_me
  · simp only [Bool.false_eq_true, if_false, arcOf] at kd ⊢; rw [htt] at kd; exact kd.2.2.2
  · simp only [if_true, arcOf] at kd ⊢; rw [htt] at kd; exact kd.2.1
end Refine.MoulinMajorityFull.Packed
