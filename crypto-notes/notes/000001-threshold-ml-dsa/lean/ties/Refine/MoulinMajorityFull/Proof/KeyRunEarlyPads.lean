import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyFrameLearn
import Refine.MoulinMajorityFull.Proof.LinkK1TailMeets
import Refine.MoulinMajorityFull.Proof.ReshareSentPads
open Common Moulin Moulin.Engine
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem key_late_padsBy {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (half : Twin →+ ZMod m) (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hi : H.l.party ∈ H.l.task.parties) {n : ℕ}
    (hc : n ≤ 2 ^ 21) (hkeys : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → (H.keys j).length = 64)
    (hnamed : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → H.streams j = some (arcAt H j H.l.party j, arcAt H j j H.l.party))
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
    (fun p hp ne => hkeys _ (mem_of_mem_erase (other p (pl ▸ hp) ne)) (mem_erase.1 (other p (pl ▸ hp) ne)).1) (by omega) hg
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
    rw [hnamed _ (mem_of_mem_erase hj) (mem_erase.1 hj).1]; rfl
  have o := mono _ hhere p hp
  rw [me] at o
  have me' : placeParty H.l.task x.place.val H.l.party = H.l.party := me
  rw [ha]
  by_cases c : x.place.val < p
  · rw [if_pos c, if_pos (o.1 c), nth, dif_pos k21, pairStream, min_eq_left c.le, max_eq_right c.le, me', hh]
  · have c' : p < x.place.val := lt_of_le_of_ne (not_lt.1 c) ne
    rw [if_neg c, if_neg (o.not.1 c), Pi.neg_apply, map_neg, nth, dif_pos k21, pairStream, min_eq_right c'.le,
      max_eq_left c'.le, me', hh]

theorem key_late_padsBy_p (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hi : H.l.party ∈ H.l.task.parties) {n : ℕ}
    (hc : n ≤ 2 ^ 21) (hkeys : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → (H.keys j).length = 64)
    (hnamed : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → H.streams j = some (arcAt H j H.l.party j, arcAt H j j H.l.party))
    (hu : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ x.place.val → (pairStream H x.place.val p Moulin.P).Unspent' Moulin.P 0 n) :
    PadsBy fpLaws x n fun k => (padOver H.l.party H.l.task.parties H.own.streams .online k).1 := by
  have := key_late_padsBy fpLaws (by decide) (AddMonoidHom.fst ..) ok hx hb hn ht hnp hs hi hc hkeys hnamed hu
    fun j a b k => by rw [arcAt_late, AddMonoidHom.coe_fst]
  simpa only [AddMonoidHom.coe_fst] using this

theorem key_late_padsBy_q (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hi : H.l.party ∈ H.l.task.parties) {n : ℕ}
    (hc : n ≤ 2 ^ 21) (hkeys : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → (H.keys j).length = 64)
    (hnamed : ∀ j ∈ H.l.task.parties, j ≠ H.l.party → H.streams j = some (arcAt H j H.l.party j, arcAt H j j H.l.party))
    (hu : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ x.place.val → (pairStream H x.place.val p q).Unspent' q 0 n) :
    PadsBy fqLaws x n fun k => (padOver H.l.party H.l.task.parties H.own.streams .online k).2 := by
  have := key_late_padsBy fqLaws (by decide) (AddMonoidHom.snd ..) ok hx hb hn ht hnp hs hi hc hkeys hnamed hu
    fun j a b k => by rw [arcAt_late, AddMonoidHom.coe_snd]
  simpa only [AddMonoidHom.coe_snd] using this
theorem key_arcOf_congr {H H' : Here G} (ek : H'.keys = H.keys) (eu : H'.runs = H.runs)
    (er : H'.l.sid = H.l.sid) (et : H'.l.task = H.l.task) (es : H'.l.party = H.l.party) : arcOf H' = arcOf H := by
  funext o i j
  unfold arcOf arcOne Link.streamId
  rw [ek, eu, er, et, es]

theorem key_pads_of_k1 (ok : G.Ok) {H0 H1 Hp : Here G} {x : link.Link} (hK1 : K1Frame H0 H1) (hF : FrameOf H1 Hp)
    (hx : LinkIs x Hp .committed) (hb : ¬ Hp.bare) (hn : Hp.l.n ≠ 0) (ht : Hp.l.task.Ok) (hnp : NewPoints Hp.l.task)
    (hs : Small Hp.l.task) (hi : Hp.l.party ∈ Hp.l.task.parties) :
    PadsBy fpLaws x 1301 (fun k => (padOver Hp.l.party Hp.l.task.parties Hp.own.streams .online k).1) ∧
      PadsBy fqLaws x 1301 (fun k => (padOver Hp.l.party Hp.l.task.parties Hp.own.streams .online k).2) := by
  obtain ⟨eN, eK, eR, eRid, eT1, eS1⟩ := hF
  have eT : Hp.l.task = H0.l.task := eT1.trans hK1.t
  have eS : Hp.l.party = H0.l.party := eS1.trans hK1.party
  have mem : ∀ i ∈ Hp.l.task.parties, i ∈ allParties H0.l.task := fun i hi => by
    rw [← eT]; exact List.mem_append_left _ ((Finset.mem_sort _).2 hi)
  have hkeys : ∀ i ∈ Hp.l.task.parties, i ≠ Hp.l.party → (Hp.keys i).length = 64 := fun i hi hne => by
    rw [eK]; exact hK1.keys i (mem i hi) (by rw [← eS]; exact hne)
  have hnamed : ∀ i ∈ Hp.l.task.parties, i ≠ Hp.l.party → Hp.streams i = some (arcAt Hp i Hp.l.party i, arcAt Hp i i Hp.l.party) :=
    fun i hi hne => by
      rw [eN, hK1.named i (mem i hi) (by rw [← eS]; exact hne), ← arcOf_eq_arcAt, ← arcOf_eq_arcAt,
        key_arcOf_congr eK eR eRid eT1 eS1, eS1]
  have hu : ∀ h : Bool, ∀ p ∈ sidePlaces Hp.l.task .Old, p ≠ x.place.val →
      (pairStream Hp x.place.val p (modulus h)).Unspent' (modulus h) 0 1301 := by
    intro h p hp hne
    obtain ⟨hpl, e⟩ := List.getElem?_eq_some_iff.1 (show (allParties Hp.l.task)[x.place.val]? = _ from hx.place)
    have pl : sidePlaces Hp.l.task .Old = Finset.Ico 0 Hp.l.task.partyList.length := by rw [sidePlaces, placesOf]
    rw [pl, Finset.mem_Ico] at hp
    have hpa : p < (allParties Hp.l.task).length := by simp [allParties]; omega
    have ho : placeParty Hp.l.task p Hp.l.party = Hp.l.task.partyList[p]'hp.2 := by
      simp only [placeParty, allParties]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hp.2]
    have hoold : placeParty Hp.l.task p Hp.l.party ∈ Hp.l.task.parties := by
      rw [ho]; exact (Finset.mem_sort _).1 (List.getElem_mem _)
    have hme : placeParty Hp.l.task x.place.val Hp.l.party = Hp.l.party := by
      simp only [placeParty]; rw [List.getD_eq_getElem _ _ hpl, e]
    have hne' : placeParty Hp.l.task p Hp.l.party ≠ Hp.l.party := by
      intro h'
      have hnd := allParties_nodup ht
      have h2 : (allParties Hp.l.task)[p] = Hp.l.party := by
        have h3 := h'; simp only [placeParty, List.getD_eq_getElem _ _ hpa] at h3; exact h3
      rw [← e] at h2
      exact hne (hnd.getElem_inj_iff.1 h2)
    have hU := hK1.unspent _ (mem _ hoold) (by rw [← eS]; exact hne') .online h
    unfold pairStream
    rcases lt_or_gt_of_ne hne with c | c
    · rw [min_eq_right c.le, max_eq_left c.le, hme]
      refine hU _ (Or.inr ?_) 1301 (by norm_num)
      simp [arcStream, eK, eRid, eT1, eS1]
    · rw [min_eq_left c.le, max_eq_right c.le, hme]
      refine hU _ (Or.inl ?_) 1301 (by norm_num)
      simp [arcStream, eK, eRid, eT1, eS1]
  exact ⟨key_late_padsBy_p ok hx hb hn ht hnp hs hi (by norm_num) hkeys hnamed (hu false),
    key_late_padsBy_q ok hx hb hn ht hnp hs hi (by norm_num) hkeys hnamed (hu true)⟩

end Refine.MoulinMajorityFull
