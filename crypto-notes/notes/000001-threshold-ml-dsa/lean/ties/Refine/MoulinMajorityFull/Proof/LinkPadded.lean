import Refine.MoulinMajorityFull.Proof.LinkPad
import Refine.MoulinMajorityFull.Proof.LinkPads
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.WireBits
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open Common _root_.Rust Moulin Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.LinkMath
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def showPad (H : Here G) (place f k : ℕ) : ZMod Moulin.P :=
  padOn place (sidePlaces H.l.task .Dealers)
    (fun p => ((runStream H.l.task H.runs H.l.party "show pad" (placeParty H.l.task (min place p) H.l.party)
      (placeParty H.l.task (max place p) H.l.party) [MoulinMajority.le 2 (f % 65536)]).draw Moulin.P k : ZMod Moulin.P))
    (fun p => ((runStream H.l.task H.runs H.l.party "show pad" (placeParty H.l.task (min place p) H.l.party)
      (placeParty H.l.task (max place p) H.l.party) [MoulinMajority.le 2 (f % 65536)]).draw Moulin.P k : ZMod Moulin.P))

omit X in
theorem padded_loop_spec (weight : field.Fp) (hw : FpOk weight) (values : secret.Secret (alloc.vec.Vec field.Fp))
    (k : Usize) (hk : k.val ≤ values.val.length) (hg : ∀ v ∈ values.val, FpOk v) :
    engine.padded_loop values weight k ⦃ r => r.val.length = values.val.length ∧ (∀ v ∈ r.val, FpOk v) ∧
      ∀ i < values.val.length, (r.val.map fpOf).getD i 0 =
        if k.val ≤ i then (values.val.map fpOf).getD i 0 * fpOf weight else (values.val.map fpOf).getD i 0 ⦄ := by
  unfold engine.padded_loop
  refine loop.spec_decr_nat (fun s => values.val.length - s.2.val) (fun s => k.val ≤ s.2.val ∧ s.2.val ≤ values.val.length ∧
    s.1.val.length = values.val.length ∧ (∀ v ∈ s.1.val, FpOk v) ∧ ∀ i < values.val.length, (s.1.val.map fpOf).getD i 0 =
      if k.val ≤ i ∧ i < s.2.val then (values.val.map fpOf).getD i 0 * fpOf weight else (values.val.map fpOf).getD i 0)
    _ _ _ ?_ ⟨le_refl _, hk, rfl, hg, fun i _ => by rw [if_neg (show ¬ (k.val ≤ i ∧ i < k.val) by omega)]⟩
  rintro ⟨vs, j⟩ ⟨a1, a2, a3, a4, a5⟩
  unfold engine.padded_loop.body
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  simp only at a1 a2 a3 a4 a5 ⊢
  split_ifs with hj
  · have hjl : j.val < vs.val.length := by scalar_tac
    have gf : FpOk vs.val[j.val] := a4 _ (List.getElem_mem _)
    step*
    · rw [f_post]; exact gf
    · rw [index_mut_back_post]
      have hl : (alloc.vec.Vec.set vs j f1).val.length = vs.val.length := by simp [alloc.vec.Vec.set_val_eq]
      have gd (l : List field.Fp) (i : ℕ) (h : i < l.length) : (l.map fpOf).getD i 0 = fpOf l[i] := by
        rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
      refine ⟨by omega, by omega, by rw [hl, a3], fun v hv => ?_, fun i hi => ?_, by omega⟩
      · rw [alloc.vec.Vec.set_val_eq] at hv
        rcases List.mem_or_eq_of_mem_set hv with h | h
        · exact a4 _ h
        · exact h ▸ f1_post
      · have hi' : i < vs.val.length := by omega
        have e5 := a5 i hi
        rw [gd _ _ (by rw [hl]; exact hi')]
        rw [gd _ _ hi'] at e5
        by_cases e : i = j.val
        · subst e
          rw [if_neg (by omega)] at e5
          rw [if_pos (by omega)]
          simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
          rw [f1_post1, f_post, e5]
        · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_ne (Ne.symm e)]
          rw [e5]
          by_cases c : k.val ≤ i ∧ i < j.val
          · rw [if_pos c, if_pos ⟨c.1, by omega⟩]
          · rw [if_neg c, if_neg (by omega)]
  · have hje : j.val = vs.val.length := by scalar_tac
    refine (spec_ok _).2 ⟨by rw [a3], a4, fun i hi => ?_⟩
    rw [a5 i hi]
    by_cases c : k.val ≤ i
    · rw [if_pos ⟨c, by omega⟩, if_pos c]
    · rw [if_neg (by omega), if_neg c]

theorem engine.padded_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hl : s ≠ .committed)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (values : secret.Secret (alloc.vec.Vec field.Fp))
    (hin : x.place.val ∈ sidePlaces H.l.task .Dealers)
    (hkey : ∀ p ∈ sidePlaces H.l.task .Dealers, p ≠ x.place.val → (H.runs (placeParty H.l.task p H.l.party)).length = 64)
    (hc : values.val.length ≤ 2 ^ 21) (hg : ∀ v ∈ values.val, fpLaws.good v)
    (hu : ∀ p ∈ sidePlaces H.l.task .Dealers, p ≠ x.place.val →
      (runStream H.l.task H.runs H.l.party "show pad" (placeParty H.l.task (min x.place.val p) H.l.party)
        (placeParty H.l.task (max x.place.val p) H.l.party) [MoulinMajority.le 2 (x.round.val % 65536)]).Unspent' Moulin.P 0 values.val.length) :
    engine.padded x values ⦃ r => bytes r.val = Bits.wrote 44 ((List.range values.val.length).map fun k =>
      (weightOf Moulin.P H.l.task .Dealers x.place.val * (values.val.map fpLaws.val).getD k 0 +
        showPad H x.place.val x.round.val k).val) ⦄ := by
  have hle := placesOf_le_length H.l.task .Dealers
  have hpl : x.place.val < (allParties H.l.task).length := by simp only [sidePlaces, Finset.mem_Ico] at hin; omega
  have hseat : (allParties H.l.task)[x.place.val] = H.l.party := by
    have := hx.place; rw [partyOfPlace_eq, List.getElem?_eq_getElem hpl] at this; exact Option.some.inj this
  have nd := allParties_nodup ht
  have hdeal : H.l.party ∈ H.l.task.dealers := by
    have := (inSide_iff ht .Dealers hpl).1 (by simpa [sidePlaces, inSide] using hin)
    rwa [hseat] at this
  unfold engine.padded
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_weight_spec fpLaws ok hnp hx.group hs .Dealers x.place hpl as ⟨w, hw1, hw2⟩
  step with padded_loop_spec w hw1 values 0#usize (by simp) hg as ⟨v1, l1, g1, e1⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift,
    bind_tc_ok, alloc.vec.Vec.deref_mut]
  have hpart : ∀ p ∈ sidePlaces H.l.task .Dealers, p ≠ x.place.val → placeParty H.l.task p H.l.party ∈ H.l.task.partners H.l.party := by
    intro p hp ne
    have hp' : p < (allParties H.l.task).length := by simp only [sidePlaces, Finset.mem_Ico] at hp; omega
    have e : placeParty H.l.task p H.l.party = (allParties H.l.task)[p] := by unfold placeParty; rw [List.getD_eq_getElem _ _ hp']
    rw [e, Task.partners, if_pos (.inl hdeal)]
    refine List.mem_erase_of_ne ?_ |>.2 (List.getElem_mem hp')
    rw [← hseat]; exact fun h => ne ((nd.getElem_inj_iff).1 h)
  have hsl : (alloc.vec.Vec.slice v1).val = v1.val := rfl
  refine spec_bind (Link.pad_run_spec fpLaws (by decide) ok hx hl hn ht hnp hs _ "show pad" (spells_toStr "show pad" (by decide +kernel))
    x.round .Dealers _ hin hpart hkey (by rw [hsl, l1]; exact hc) (by rw [hsl]; exact g1) (by rw [hsl, l1]; exact hu))
    fun s1 ⟨r1, r2, r3⟩ => ?_
  have hd : (alloc.vec.Vec.deref ((fun t => t) ((fun s => ({ slice := s } : alloc.vec.Vec field.Fp)) s1))).val = s1.val := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; rfl
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  refine spec_mono (Bits.write_values_spec fpLaws rfl (by rw [Bits.bits_p]; decide) _ (by rw [hd]; exact r2)
    (by rw [hd, r1, hsl, l1, Bits.bits_p]; omega)) fun r hr => ?_
  rw [hr, Bits.bits_p]
  congr 1
  refine List.ext_getElem (by simp [Bits.residues, hd, r1, hsl, l1]) fun k h1 h2 => ?_
  have hk : k < values.val.length := by simpa using h2
  have hk1 : k < s1.val.length := by rw [r1, hsl, l1]; exact hk
  have a := r3 k (by rw [hsl, l1]; exact hk)
  have b := e1 k hk
  rw [if_pos (Nat.zero_le _)] at b
  rw [hsl] at a
  have c : (List.map fpLaws.val v1.val).getD k 0 = (List.map fpOf v1.val).getD k 0 := rfl
  rw [c, b, List.getD_eq_getElem _ _ (by simpa using hk1), List.getElem_map] at a
  simp only [Bits.residues, hd, List.getElem_map, List.getElem_range]
  rw [a, showPad, mul_comm]
  congr 2
  rw [← hw2]; rfl

def ShowArcs (H : Here G) (f : ℕ) : Prop := ∀ j ∈ H.l.task.dealers.erase H.l.party, ∀ n : Fin (2 ^ 21),
  ((H.own.streams j).1 (.opening (.ofNat 32 f)) n).1 =
      ((runStream H.l.task H.runs H.l.party "show pad" H.l.party j [MoulinMajority.le 2 f]).draw Moulin.P n : Fp) ∧
    ((H.own.streams j).2 (.opening (.ofNat 32 f)) n).1 =
      ((runStream H.l.task H.runs H.l.party "show pad" j H.l.party [MoulinMajority.le 2 f]).draw Moulin.P n : Fp)

theorem engine.padded_game (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hl : s ≠ .committed)
    (hn : H.l.n ≠ 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (values : secret.Secret (alloc.vec.Vec field.Fp))
    (hin : x.place.val ∈ sidePlaces H.l.task .Dealers)
    (hkey : ∀ p ∈ sidePlaces H.l.task .Dealers, p ≠ x.place.val → (H.runs (placeParty H.l.task p H.l.party)).length = 64)
    (hc : values.val.length ≤ 2 ^ 21) (hg : ∀ v ∈ values.val, fpLaws.good v)
    (hu : ∀ p ∈ sidePlaces H.l.task .Dealers, p ≠ x.place.val →
      (runStream H.l.task H.runs H.l.party "show pad" (placeParty H.l.task (min x.place.val p) H.l.party)
        (placeParty H.l.task (max x.place.val p) H.l.party) [MoulinMajority.le 2 (x.round.val % 65536)]).Unspent' Moulin.P 0 values.val.length)
    (hf : x.round.val < 32) (harcs : ShowArcs H x.round.val) (y : ℕ → Fp)
    (hy : ∀ k < values.val.length, (values.val.map fpOf).getD k 0 = y k) :
    engine.padded x values ⦃ r => bytes r.val =
      MoulinMajority.pack [(false, values.val.length)] (PartyState.padded H.l.task H.l.party H.own x.round.val values.val.length y) ⦄ := by
  have hle := placesOf_le_length H.l.task .Dealers
  have hpl : x.place.val < (allParties H.l.task).length := by simp only [sidePlaces, Finset.mem_Ico] at hin; omega
  have hseat : (allParties H.l.task)[x.place.val] = H.l.party := by
    have := hx.place; rw [partyOfPlace_eq, List.getElem?_eq_getElem hpl] at this; exact Option.some.inj this
  have hdeal : H.l.party ∈ H.l.task.dealers := by
    have := (inSide_iff ht .Dealers hpl).1 (by simpa [sidePlaces, inSide] using hin)
    rwa [hseat] at this
  have dle : dealersEnd H.l.task ≤ H.l.task.partyList.length := by
    unfold dealersEnd; split <;> omega
  have pl : sidePlaces H.l.task .Dealers = Finset.Ico 0 (dealersEnd H.l.task) := by rw [sidePlaces, placesOf]
  have here : x.place.val < dealersEnd H.l.task := by simpa [pl] using hin
  have hdl : H.l.task.dealers = H.l.task.partyList.take (dealersEnd H.l.task) := by
    have := placesOf_parties H.l.task .Dealers
    simp only [placesOf, sideParties, List.drop_zero, Nat.sub_zero] at this
    rw [← this, List.take_append_of_le_length dle]
  set seat := fun p => placeParty H.l.task p H.l.party with hs_def
  have at' (p) (hp : p < dealersEnd H.l.task) : seat p = H.l.task.partyList[p]'(by omega) := by
    simp only [seat, placeParty, allParties]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
  have me : seat x.place.val = H.l.party := by rw [at' _ here]; rw [← hseat]; simp [allParties, List.getElem_append_left (show x.place.val < H.l.task.partyList.length by omega)]
  have mono : ∀ p ∈ Finset.Ico 0 (dealersEnd H.l.task), ∀ q ∈ Finset.Ico 0 (dealersEnd H.l.task), p < q ↔ seat p < seat q :=
    fun p hp q hq => by
      rw [at' p (Finset.mem_Ico.1 hp).2, at' q (Finset.mem_Ico.1 hq).2]
      exact ((Finset.sortedLT_sort _).getElem_lt_getElem_iff).symm
  have img : (Finset.Ico 0 (dealersEnd H.l.task)).image seat = H.l.task.dealers.toFinset := by
    ext j
    simp only [Finset.mem_image, Finset.mem_Ico, List.mem_toFinset, hdl, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩; exact ⟨p, by omega, (at' p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, ⟨Nat.zero_le _, by omega⟩, at' p (by omega)⟩
  have hhere : x.place.val ∈ Finset.Ico 0 (dealersEnd H.l.task) := by simpa using here
  have other (p) (hp : p ∈ Finset.Ico 0 (dealersEnd H.l.task)) (ne : p ≠ x.place.val) :
      seat p ∈ H.l.task.dealers.toFinset.erase H.l.party := by
    rw [← img, ← me, LinkPad.image_erase seat _ mono _ hhere]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, hp⟩)
  refine spec_mono (engine.padded_spec ok hx hl hn ht hnp hs values hin hkey hc hg hu) fun r hr => ?_
  rw [hr, Bits.pack_one, show width false = 44 from rfl]
  congr 1
  simp only [Bits.wordsOf, Bool.false_eq_true, if_false]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < values.val.length := List.mem_range.1 hk
  congr 1
  simp only [PartyState.padded, MoulinMajority.cut, if_pos hk', Pi.add_apply, Prod.fst_add, Pi.smul_apply, ofP, smul_eq_mul]
  have hv : (values.val.map fpLaws.val).getD k 0 = y k := hy k hk'
  rw [hv, Prod.fst_mul]
  congr 1
  ·
    have w := weightOf_game (m := Moulin.P) ht .Dealers hpl
    rw [hseat, if_pos (by simpa [sideParties] using hdeal)] at w
    rw [w, weightIn, if_pos (List.mem_toFinset.2 hdeal), MoulinMajority.weight, Prod.fst_prod, show (y k, (0 : Fq)).1 = y k from rfl]
    congr 1
    exact Finset.prod_congr (by simp only [sideParties]; convert rfl) fun c _ => by simp
  ·
    have f32 : x.round.val % 65536 = x.round.val := Nat.mod_eq_of_lt (by omega)
    have k21 : k < 2 ^ 21 := by omega
    have er := LinkPad.image_erase seat _ mono _ hhere
    rw [img, me] at er
    rw [showPad, padOver, if_pos (List.mem_toFinset.2 hdeal), Finset.sum_apply, Prod.fst_sum, pl, LinkMath.padOn,
      if_pos hhere, er, Finset.sum_image fun a ha b hb e => LinkPad.injOn_of_order seat _ mono (Finset.mem_of_mem_erase ha)
        (Finset.mem_of_mem_erase hb) e]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨ne, hp'⟩ := Finset.mem_erase.1 hp
    have hj : seat p ∈ H.l.task.dealers.erase H.l.party := by
      have h := other p hp' ne
      simp only [Finset.mem_erase, List.mem_toFinset] at h
      exact (List.mem_erase_of_ne h.1).2 h.2
    have a := harcs _ hj ⟨k, k21⟩
    have o := mono _ hhere p hp'
    rw [me] at o
    have me' : placeParty H.l.task x.place.val H.l.party = H.l.party := me
    by_cases c : x.place.val < p
    · rw [if_pos c, if_pos (o.1 c), min_eq_left c.le, max_eq_right c.le, f32, me', nth, dif_pos k21, a.1]
    · have c' : p < x.place.val := lt_of_le_of_ne (not_lt.1 c) ne
      rw [if_neg c, if_neg (o.not.1 c), min_eq_right c'.le, max_eq_left c'.le, f32, me', Pi.neg_apply, Prod.fst_neg,
        nth, dif_pos k21, a.2]
end Refine.MoulinMajorityFull
