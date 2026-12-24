import LargeRobust.Witness.Rounds

/-! # Written scripts reach each step of the disputes

Beside the true vault and a fixed hash, for each profile and corrupt set in bounds. The scripts read the book only. Corrupt holders make no call, since the model takes
their messages and votes as sent. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open LargeTables (Profile)
variable {p : Profile} {W : Wires p} {C C' S : Finset p.Party} {msg : Bytes} {h k : p.Party} {c : Chal} {H : Bytes → Out} {key : Key} {Q : ℕ}

variable (H key C C' Q) in
/-- Some end of the script on the code of the statement meets P. -/
def Plays (l : Steps W) (P : Book W → Vault W → Prop) : Prop := ∃ e ∈ (fixed H ((around C C' Q (script l {})).serve (keeper key) {})).support, P e.1.2 e.2
theorem Leads.plays {l P} (a : Leads H key none C C' Q l ({} : Book W) {} P) : Plays C C' H key Q l P := by
  have := a.ends; rwa [Ends, aroundBy_none] at this
theorem setting (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) : Setting W C C' S h := ⟨b.ok.slot, b.ok.one, b.card.le, hS, hh⟩
theorem big (b : Bounded W C C') : p.f + 1 ≤ p.T := by have := b.ok.quorum; omega
variable {r : Option Rule} {B : Book W} {V : Vault W} {O L o l} {P : Book W → Vault W → Prop} {t : p.Toss}
/-- The verdict on a live list whose kit passes. -/
theorem asked (a : At key B (numberedAt key V S msg c (V.base.coins 0)) O L o) (pass : V.Bit 0 (W.tr (V.value key 0 0 c)))
    (next : ∀ B' x, x.list = listOf S msg → x.passed = some true → At key B' (only x) O L o → Leads H key r C C' Q l B' V P) :
    Leads H key r C C' Q ((fun _ => .ask 0) :: l) B V P := by
  let x : Record W := ⟨listOf S msg, V.base.coins 0, some (viewOf S msg c (V.base.coins 0) none, V.value key 0 0 c), V.base.coins 0 = V.base.coins 0, some true⟩
  refine .gives (B' := B.note x) (a := some { bit := True, response := some (V.base.masks 0 + modq (scale c key.2.1)) }) a.key ?_
    (next _ x rfl rfl ⟨a.key, by simp [Book.note, a.records, only, x, listOf], a.opened, a.released, a.own⟩)
  simp only [actBy, Book.act, a.records, only, update_self, Option.elim_some, viewOf, and_self, if_true]
  refine (gives_vault (x := .verdict 0 0 c (W.tr (V.value key 0 0 c))) (a := some (V.base.masks 0 + modq (scale c key.2.1))) ((PMF.pure_map ..).trans ?_)).map' (by simp [x, viewOf])
  erw [if_pos ((bit_iff ..).1 pass)]; rfl

variable (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q)
include b hS hh e
/-- **List, Number, Release and the call for the verdict give a pass.** -/
theorem passes : Plays C C' H key Q (upToRelease (W := W) C C' S msg h ++ [fun _ => .ask 0]) fun B _ =>
    (∃ x ∈ B.records 0, x.list = listOf S msg ∧ x.passed = some true) ∧ ∃ v : View W, v.list = listOf S msg ∧ v.poly ≠ none ∧ B.Agreed C v := by
  refine Leads.plays <| toRelease (setting b hS hh) e True fun _ V a pass => asked a (pass.2 trivial) fun _ x y z a => .nil
    ⟨⟨x, by rw [a.records]; exact update_self .., y, z⟩, viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c))), rfl, nofun, fun j hj => ?_⟩
  rw [a.called, third, if_pos (show j ∈ S \ C from hj)]; exact .inl rfl
/-- **A dispute on d₂ after Number.** -/
theorem disputes : Plays C C' H key Q (upToNumber (W := W) C S msg h id ++ (burns C S (held S msg h) ∅ ++ [fun B => .dispute h (held S msg h B) univ])) fun B _ =>
    ∃ v ∈ B.opened, v.chal = some c ∧ B.Agreed C v ∧ B.Quorum C (.burn v) := by
  refine Leads.plays <| toNumber (setting b hS hh) e True id fun B V a _ => ?_
  have own : (second C S msg c (V.base.coins 0) h : Own W).lists 0 = some (viewOf S msg c (V.base.coins 0) none) := by rw [second, if_pos hh]; exact sent_lists ..
  refine burnt a hh (fun B' _ => held_eq own B') (fun j hj B' o' a' z _ _ => ?_) (fun j hj B' o' a' z _ => ?_) fun B' a' => ?_
  · have z := z.trans (if_pos hj)
    exact gives_burn (.inl ⟨nofun, by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩)
  · exact gives_burn (.inr ⟨rfl, (a'.witness hS (z.trans (outside hj)) _).imp_right .inl⟩)
  · have hc := (mem_sdiff.1 hh).2
    have q := a'.counts fun j hj => (burnt_after j hj).2
    refine .gives (B' := { B' with opened := insert _ B'.opened }) a'.key (by
      rw [held_eq own B' (by rw [a'.lists, if_neg hc]; rfl)]; exact gives_open rfl (a'.all.2 (burnt_after h hc).1) (.inl q)) (.nil ⟨_, .inl rfl, rfl, fun j hj => ?_, univ, q⟩)
    change _ ∈ B'.called j
    rw [a'.called, if_neg (mem_sdiff.1 hj).2, second, if_pos (show j ∈ S \ C from hj)]; exact .inl rfl
/-- **A dispute on d₂ before the list is complete:** all honest holders burn as witnesses, on any told coin and any challenge. -/
theorem disputesEarly (t : p.Toss) (c' : Chal) : Plays C C' H key Q (stock C ++ (burns C S (fun _ => viewOf S msg c' t none) ∅ ++
    [fun _ => .dispute h (viewOf (W := W) S msg c' t none) univ])) fun B _ => viewOf S msg c' t none ∈ B.opened ∧ B.records 0 = none := by
  refine Leads.plays <| stocked e b.ok.one True fun B V a _ => ?_
  refine burnt (o := stocks C) a hh (fun _ _ _ => rfl) (fun j hj B' o' a' z _ _ => ?_) (fun j hj B' o' a' z _ => ?_) fun B' a' => ?_
  · exact gives_burn (.inr ⟨rfl, (a'.witness hS (z.trans (if_neg (mem_sdiff.1 hj).2)) _).imp_right .inl⟩)
  · exact gives_burn (.inr ⟨rfl, (a'.witness hS (z.trans (if_neg (mem_compl.1 (mem_sdiff.1 hj).1))) _).imp_right .inl⟩)
  · exact .gives a'.key (gives_open rfl (a'.all.2 (burnt_after h (mem_sdiff.1 hh).2).1) (.inl (a'.counts fun j hj => (burnt_after j hj).2)))
      (.nil ⟨.inl rfl, congrFun a'.records 0⟩)
/-- **A dispute on d₃** reaches (E2) at all honest holders, and (E4) at a pass. -/
theorem finishes : Plays C C' H key Q (upToRelease (W := W) C C' S msg h ++ (burns C S (held S msg h) S ++
    finishing C h (held S msg h) (through W.ptsE W.slotE C' 1))) fun B _ => ∃ v ∈ B.released, v.list = listOf S msg ∧ ∀ j ∉ C, v ∈ B.told j := by
  have s := setting b hS hh
  refine Leads.plays <| toRelease s e True fun B V a pass => burntThird s (big b) rfl a fun B' a' => ?_
  have g := through_spec s.slot.2 C' (1 : W.E)
  refine finished (v := viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c)))) a' (mem_sdiff.1 hh).2
    (fun B'' _ => held_eq (by simp only [if_neg (mem_sdiff.1 hh).2, third, if_pos hh, Own.burn, Own.vote, Own.markAll, sent_lists]) B'') nofun burnt_after
    (fun j hj => no_pass hj) (g.1.trans s.card) (.inl g.2.1) (.inl fun j => ?_) fun B'' _ y z => ⟨_, y, rfl, z⟩
  rw [number_through s]; erw [if_pos (pass.2 trivial)]; exact g.2.2 j
/-- **The long release:** after a pass all honest signers are shown their keys, and an honest holder outside S gives the response. -/
theorem helps (hk : k ∈ Cᶜ \ S) : Plays C C' H key Q (upToRelease (W := W) C C' S msg h ++ ((fun _ => .ask 0) ::
    ((S \ C).toList.map (fun j _ => .show j 0) ++ [fun B => .help k (held S msg h B) S]))) fun B _ => ∃ v ∈ B.released, v.list = listOf S msg := by
  refine Leads.plays <| toRelease (setting b hS hh) e True fun B V a pass => asked a (pass.2 trivial) fun B₁ x y z a₁ => ?_
  set v : View W := viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c))) with hv
  refine Leads.loop a₁ _ (fun j => (third C S msg c (V.base.coins 0) (through W.pts W.slot C' (V.value key 0 0 c)) j).vote (.unlock v)) _ (fun j hj B' o' a' u _ _ => ?_) fun B' a' => ?_
  · have hl : B'.lists j 0 = some v := by rw [a'.lists, u, third, if_pos hj]; exact sent_lists ..
    simp only [actBy, Book.act, hl, Option.elim_some]
    rw [if_pos ⟨nofun, x, a'.records ▸ update_self .., y, z⟩]
    exact ⟨_, _, gives_pure _, changes_vote ((a'.own j).trans u)⟩
  · have w := a'.witness (j := k) (msg := msg) (t := V.base.coins 0) (c := c) hS (by simp only [third, if_neg fun m : k ∈ S \ C => (mem_sdiff.1 hk).2 (mem_sdiff.1 m).1, stocks,
      if_neg (mem_compl.1 (mem_sdiff.1 hk).1)]) v.poly
    obtain ⟨u, B'', g, m, -⟩ := gives_help (H := H) (key := key) (r := none) (C' := C') (Q := Q) (V := V) (G := S) w.1 nofun
      (.inr ⟨Subset.rfl, hS ▸ big b, fun i hi => by rw [a'.votes, if_pos hi]; exact .inl rfl⟩) (w.2 _ (mem_all.2 (.inr (.inl rfl))))
    exact .gives a'.key (by rw [held_eq (x := own B' h) (v := v) (by rw [a'.own, if_pos hh, third, if_pos hh]; simp only [Own.vote, hv, sent_lists]) B' rfl]; exact g) (.nil ⟨_, m, rfl⟩)

end LargeRobust.Witness
