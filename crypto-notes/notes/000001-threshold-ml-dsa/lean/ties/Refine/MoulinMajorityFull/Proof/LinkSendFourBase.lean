import Refine.MoulinMajorityFull.Proof.LinkSendBadTags
open MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem test_tags_untagged (x : link.Link) (ld : Received) (i : Usize) (fl : wire.Field) (hfl : ld.field i = ok fl)
    (hn : tagNameOf (routeOf fl) = none) : x.test_tags ld i = ok (.Ok (), x) := by
  unfold link.Link.test_tags
  simp only [hfl, bind_tc_ok]
  obtain ⟨rt, hrt, rfl⟩ := spec_imp_exists (field_route_spec fl)
  rw [hrt, bind_tc_ok]
  obtain ⟨o, ho, rfl⟩ := spec_imp_exists (link.tag_name_spec (routeOf fl))
  rw [ho, bind_tc_ok, hn]

omit X in
theorem tagName_of_fieldIs {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (h : FieldIs t n kept c f) :
    tagNameOf (routeOf c) = (if Tagged f then some c.name else none) ∧
      (Tagged f = true → fieldTagName f = some (nameOf c.name)) := by
  obtain ⟨-, -, hk⟩ := h
  have key : ∀ k, c.kind.val = k → k < 8 → tagNameOf (routeOf c) = tagNameOf (routeOfNat c.name k) :=
    fun k e hk => by rw [routeOf_kind e hk]
  cases f with
  | echo w by' to' x more =>
    obtain ⟨e, hw, -⟩ := hk
    rw [key 2 e (by decide)]
    simp [routeOfNat, tagNameOf, Tagged, fieldTagName, hw]
  | batched w x =>
    obtain ⟨e, hw, -⟩ := hk
    have e8 : c.kind = 8#u32 := by scalar_tac
    have hr : routeOf c = .Spread c.name := by unfold routeOf; rw [e8]; rfl
    simp [hr, tagNameOf, Tagged, fieldTagName, hw]
  | toCoordinator _ x =>
    obtain ⟨e, -⟩ := hk
    cases kept
    · simp only [Bool.false_eq_true, if_false] at e
      rw [key 5 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
    · simp only [if_true] at e
      rw [key 6 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | nonces => obtain ⟨e, -⟩ := hk; rw [key 0 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | list x => obtain ⟨e, -⟩ := hk; rw [key 0 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | sum _ x => obtain ⟨e, -⟩ := hk; rw [key 1 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | ciphertexts _ to' => obtain ⟨e, -⟩ := hk; rw [key 3 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | deal b => obtain ⟨e, -⟩ := hk; rw [key 4 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | octets _ => obtain ⟨e, -⟩ := hk; rw [key 5 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | word k => obtain ⟨e, -⟩ := hk; rw [key 7 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | image k => obtain ⟨e, -⟩ := hk; rw [key 7 e (by decide)]; simp [routeOfNat, tagNameOf, Tagged]
  | packed m =>
    obtain ⟨e, -⟩ := hk
    split at e
    · rw [routeOf_nine e]; simp [tagNameOf, Tagged]
    · rw [routeOf_ten e]; simp [tagNameOf, Tagged]
  | clear _ => exact hk.elim

theorem test_tags_ungot {t : MoulinMajority.Task G} (x : link.Link) (hc : QuorumIs x.quorum.val t) (hsm : Small t) (ld : Received)
    (i : Usize) (fl : wire.Field) (hfl : ld.field i = ok fl) (nm : wire.Name) (hnm : tagNameOf (routeOf fl) = some nm)
    (hin : ¬ inTarget t fl.to x.place.val) : x.test_tags ld i = ok (.Ok (), x) := by
  unfold link.Link.test_tags
  simp only [hfl, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  obtain ⟨rt, hrt, rfl⟩ := spec_imp_exists (field_route_spec fl)
  rw [hrt, bind_tc_ok]
  obtain ⟨o, ho, rfl⟩ := spec_imp_exists (link.tag_name_spec (routeOf fl))
  rw [ho, bind_tc_ok, hnm]
  obtain ⟨g, hg, rfl⟩ := spec_imp_exists (field_takes_spec (c := fl) hc hsm x.place)
  rw [Loops.takersOf_other fun e => by rw [e] at hnm; cases hnm] at hg
  replace hg : fl.takes x.quorum.val x.place = ok (decide (inTarget t fl.to x.place.val)) := by rw [hg]; congr
  simp only [hg, bind_tc_ok, decide_eq_false hin, Bool.false_eq_true, if_false]

omit X in
theorem sources_of_gets {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (ht : t.Ok)
    (h : FieldIs t n kept c f) (htag : Tagged f = true) {j : Party G} (hj : j ∈ targetParties t c.to) :
    f.sources t j = (f.senders t).erase j := by
  obtain ⟨hsd, -, hk⟩ := h
  have hnd := targetParties_nodup ht c.to
  have hsnd : (f.senders t).Nodup := hsd ▸ Loops.sideParties_nodup ht c.from
  rw [sources_tagged htag, hsnd.erase_eq_filter]
  cases f with
  | echo w by' to' xf more =>
    obtain ⟨-, -, -, -, hto, -⟩ := hk
    rw [hto] at hj hnd
    refine List.filter_congr fun i _ => ?_
    simp only [Field.targets, hnd.mem_erase_iff, hj, and_true, ne_eq, decide_not]
    by_cases e : j = i
    · simp [e]
    · simp [e, Ne.symm e]
  | batched w xf =>
    obtain ⟨-, -, -, -, hto, -, z⟩ := hk
    rw [targetParties_zero z, hto] at hj hnd
    refine List.filter_congr fun i _ => ?_
    simp only [Field.targets, hnd.mem_erase_iff, hj, and_true, ne_eq, decide_not]
    by_cases e : j = i
    · simp [e]
    · simp [e, Ne.symm e]
  | _ => simp [Tagged] at htag

omit X in
theorem sources_ungot {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G}
    (h : FieldIs t n kept c f) (htag : Tagged f = true) {j : Party G} (hj : j ∉ targetParties t c.to) : f.sources t j = [] := by
  rw [sources_tagged htag, List.filter_eq_nil_iff]
  intro i _ m
  refine hj ?_
  cases f <;> try cases htag
  · rw [h.2.2.2.2.2.2.1]; exact List.mem_of_mem_erase (of_decide_eq_true m)
  · rw [targetParties_zero h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1]; exact List.mem_of_mem_erase (of_decide_eq_true m)

instance instInhabitedSliceU8Four : Inhabited (Slice U8) := ⟨alloc.vec.Vec.deref (alloc.vec.Vec.new U8)⟩

def pickAt {β : Type} [Inhabited β] (F : Usize → Result β) (m : ℕ) : β :=
  if h : ∃ e, F ⟨BitVec.ofNat _ m⟩ = ok e then Classical.choose h else default

omit X in
theorem pickAt_eq {β : Type} [Inhabited β] (F : Usize → Result β) (k : Usize) {e : β} (h : F k = ok e) :
    F k = ok (pickAt F k.val) := by
  have hk : (⟨BitVec.ofNat _ k.val⟩ : Usize) = k := by
    apply UScalar.eq_of_val_eq; simp
  have hex : ∃ e, F ⟨BitVec.ofNat _ k.val⟩ = ok e := ⟨e, by rw [hk]; exact h⟩
  unfold pickAt
  rw [dif_pos hex]
  have := Classical.choose_spec hex
  exact (congrArg F hk).symm.trans this

def pickN {β : Type} [Inhabited β] (F : ℕ → Result β) (m : ℕ) : β :=
  if h : ∃ e, F m = ok e then Classical.choose h else default

omit X in
theorem pickN_eq {β : Type} [Inhabited β] (F : ℕ → Result β) (m : ℕ) {e : β} (h : F m = ok e) : F m = ok (pickN F m) := by
  have hex : ∃ e, F m = ok e := ⟨e, h⟩
  unfold pickN
  rw [dif_pos hex]
  exact Classical.choose_spec hex

end Refine.MoulinMajorityFull
