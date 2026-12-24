import Refine.MoulinMajorityFull.Proof.LinkPad
import Refine.MoulinMajorityFull.Proof.LinkPads
import Refine.MoulinMajorityFull.Proof.LocalNamed
import Refine.MoulinMajorityFull.Proof.MovedEntry
open Common Moulin Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.LinkMath
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure LateReady (H : Here G) (place : ℕ) (n : ℕ × ℕ) : Prop where
  partners : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → j ∈ H.l.task.partners H.l.party
  keys : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → (H.keys j).length = 64
  named : NamedArcs H
  unspentP : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ place → (pairStream H place p Moulin.P).Unspent' Moulin.P 0 n.1
  unspentQ : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ place → (pairStream H place p q).Unspent' q 0 n.2

theorem late_padsBy {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (half : Twin →+ ZMod m) (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hi : H.l.party ∈ H.l.task.parties) {n : ℕ}
    (hc : n ≤ 2 ^ 21) {c : ℕ × ℕ} (hr : LateReady H x.place.val c)
    (hu : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ x.place.val → (pairStream H x.place.val p m).Unspent' m 0 n)
    (hh : ∀ j a b k, half (arcAt H j a b .online k) =
      ((X.prfOf (H.keys j) "pad" [H.l.sid, H.l.task.part a, H.l.task.part b, le 8 m]).draw m k : ZMod m)) :
    PadsBy L x n fun k => half (padOver H.l.party H.l.task.parties H.own.streams .online k) := by
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.1 (show (allParties H.l.task)[x.place.val]? = _ from hx.place)
  have pl : sidePlaces H.l.task .Old = Ico 0 H.l.task.partyList.length := by rw [sidePlaces, placesOf]
  have here : x.place.val < H.l.task.partyList.length := by
    have := (inSide_iff ht .Old hp).2 (by rw [e, sideParties, Task.partyList, mem_sort]; exact hi)
    rw [inSide, placesOf] at this; exact this.2
  set seat := fun p => placeParty H.l.task p H.l.party with hseat
  have at' (p) (hp : p < H.l.task.partyList.length) : seat p = H.l.task.partyList[p] := by
    simp only [seat, placeParty, allParties]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hp]
  have me : seat x.place.val = H.l.party := by simp only [seat, placeParty]; rw [List.getD_eq_getElem _ _ hp, e]
  have mono : ∀ p ∈ Ico 0 H.l.task.partyList.length, ∀ q ∈ Ico 0 H.l.task.partyList.length, p < q ↔ seat p < seat q := fun p hp q hq => by
    rw [at' p (mem_Ico.1 hp).2, at' q (mem_Ico.1 hq).2]
    exact ((sortedLT_sort _).getElem_lt_getElem_iff).symm
  have img : (Ico 0 H.l.task.partyList.length).image seat = H.l.task.parties := by
    ext j
    simp only [mem_image, mem_Ico]
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩; rw [at' p hp, ← mem_sort (· ≤ ·)]; exact List.getElem_mem _
    · intro hj
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 hj)
      exact ⟨p, ⟨Nat.zero_le _, hp⟩, at' p hp⟩
  have hhere : x.place.val ∈ Ico 0 H.l.task.partyList.length := by simpa using here
  have other (p) (hp : p ∈ Ico 0 H.l.task.partyList.length) (ne : p ≠ x.place.val) : seat p ∈ H.l.task.parties.erase H.l.party := by
    rw [← img, ← me, LinkPad.image_erase seat _ mono _ hhere]
    exact mem_image_of_mem _ (mem_erase.2 ⟨ne, hp⟩)
  obtain ⟨md, hmd, hmv⟩ := spec_imp_exists L.modulus
  intro v hv hg
  refine spec_mono (Link.pad_spec L hw md hmd hmv ok hx hb hn ht hnp hs v (pl ▸ hhere)
    (fun p hp ne => hr.keys _ (mem_of_mem_erase (other p (pl ▸ hp) ne)) (mem_erase.1 (other p (pl ▸ hp) ne)).1) (by omega) hg
    fun p hp ne => hv ▸ hu p hp ne) fun r ⟨r1, r2, r3⟩ => ⟨r1.trans hv, r2, fun k hk => ?_⟩
  have k21 : k < 2 ^ 21 := by omega
  have er := LinkPad.image_erase seat _ mono _ hhere
  rw [img, me] at er
  beta_reduce
  rw [r3 k (hv ▸ hk), padOver, if_pos hi, Finset.sum_apply, map_sum, pl, LinkMath.padOn, if_pos hhere, er]
  refine congrArg _ ?_
  rw [sum_image fun a ha b hb e => LinkPad.injOn_of_order seat _ mono (mem_of_mem_erase ha) (mem_of_mem_erase hb) e]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ne, hp⟩ := mem_erase.1 hp
  have hj := other p hp ne
  have ha : H.own.streams (seat p) = (arcAt H (seat p) H.l.party (seat p), arcAt H (seat p) (seat p) H.l.party) := by
    show (H.streams (seat p)).getD 0 = _
    rw [hr.named _ (hr.partners _ (mem_of_mem_erase hj) (mem_erase.1 hj).1)]; rfl
  have o := mono _ hhere p hp
  rw [me] at o
  have me' : placeParty H.l.task x.place.val H.l.party = H.l.party := me
  rw [ha]
  by_cases c : x.place.val < p
  · rw [if_pos c, if_pos (o.1 c), nth, dif_pos k21, pairStream, min_eq_left c.le, max_eq_right c.le, me', hh]
  · have c' : p < x.place.val := lt_of_le_of_ne (not_lt.1 c) ne
    rw [if_neg c, if_neg (o.not.1 c), Pi.neg_apply, map_neg, nth, dif_pos k21, pairStream, min_eq_right c'.le,
      max_eq_left c'.le, me', hh]

theorem arcAt_late (H : Here G) (j a b : Party G) (k : Fin (2 ^ 21)) : arcAt H j a b .online k =
    (((X.prfOf (H.keys j) "pad" [H.l.sid, H.l.task.part a, H.l.task.part b, le 8 Moulin.P]).draw Moulin.P k : Fp),
      ((X.prfOf (H.keys j) "pad" [H.l.sid, H.l.task.part a, H.l.task.part b, le 8 q]).draw q k : Fq)) := by
  unfold arcAt arcStream
  rw [if_pos rfl, if_pos rfl, Option.elim_some, Option.elim_some]
  unfold drawnOf
  rw [show modulus false = Moulin.P from rfl, show modulus true = q from rfl]
  rfl
theorem late_padsBy_p (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hi : H.l.party ∈ H.l.task.parties) {n : ℕ × ℕ}
    (hc : n.1 ≤ 2 ^ 21) (hr : LateReady H x.place.val n) :
    PadsBy fpLaws x n.1 fun k => (padOver H.l.party H.l.task.parties H.own.streams .online k).1 := by
  have := late_padsBy fpLaws (by decide) (AddMonoidHom.fst ..) ok hx hb hn ht hnp hs hi hc hr hr.unspentP fun j a b k => by
    rw [arcAt_late, AddMonoidHom.coe_fst]
  simpa only [AddMonoidHom.coe_fst] using this
theorem late_padsBy_q (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hi : H.l.party ∈ H.l.task.parties) {n : ℕ × ℕ}
    (hc : n.2 ≤ 2 ^ 21) (hr : LateReady H x.place.val n) :
    PadsBy fqLaws x n.2 fun k => (padOver H.l.party H.l.task.parties H.own.streams .online k).2 := by
  have := late_padsBy fqLaws (by decide) (AddMonoidHom.snd ..) ok hx hb hn ht hnp hs hi hc hr hr.unspentQ fun j a b k => by
    rw [arcAt_late, AddMonoidHom.coe_snd]
  simpa only [AddMonoidHom.coe_snd] using this
end Refine.MoulinMajorityFull
