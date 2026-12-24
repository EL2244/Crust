import Refine.MoulinHelped.Join.FrameWire
import Refine.MoulinHelped.Join.Linked
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick) {s s' : OnState G}

theorem apart_of_nil (h : s.1.1.links = []) : Apart s ∧ NamesIn s := ⟨fun c l e => by simp [h] at e, fun c l e => by simp [h] at e⟩
theorem wire_framed (hA : Apart s) (hN : NamesIn s) (x : ByteMove G) (f : Feed) :
    let s' := joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1
    Apart s' ∧ NamesIn s' ∧ Framed (movedAt x) s s' := Frame.good_move hA hN x f
theorem wire_stop_state (c : ℕ) (f : Feed) :
    let g := wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f
    g.2.1.1 = { s.1.1 with links := s.1.1.links.modify c ({ · with isOpen := false }) } ∧ g.2.1.2.1.2 = s.1.2.2.2 ∧
      g.2.1.2.1.1.tables = s.1.2.2.1.tables ∧ g.2.1.2.1.1.committed = s.1.2.2.1.committed ∧ g.2.1.2.2 = s.2 ∧ g.2.2 = f := by
  show (let y := Msg.runW k X ch (act k (.abort c)) s.1.1 (s.1.2.2, s.2) f
    y.1.2 = _ ∧ y.2.1.1.2 = _ ∧ y.2.1.1.1.tables = _ ∧ y.2.1.1.1.committed = _ ∧ y.2.1.2 = _ ∧ y.2.2 = f)
  simp only [act]
  rw [Msg.runW_bind, runW_get]
  dsimp only
  split
  · next l hl =>
    have e : s.1.1.links.modify c ({ · with isOpen := false }) = s.1.1.links.set c { l with isOpen := false } := by
      refine List.ext_getElem? fun i => ?_
      by_cases e : c = i
      · subst e; rw [List.getElem?_modify_eq, List.getElem?_set_self', hl]; rfl
      · rw [List.getElem?_modify_ne _ _ e, List.getElem?_set_ne e]
    rw [Msg.runW_bind, runW_need, e]
    split_ifs with ho
    · dsimp only
      rw [Msg.runW_bind, runW_modify]
      dsimp only
      rw [Frame.run_down]
      have := (Frame.vault_stop_state (k := k) (X := X) (ch := ch) l (s.1.2.2, s.2) f).2
      split <;> exact ⟨rfl, this⟩
    · refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hl
      rw [← Bool.eq_false_iff.2 ho, List.set_getElem_self]
  · next hl =>
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [List.modify_eq_self (List.getElem?_eq_none_iff.1 (Option.eq_none_iff_forall_ne_some.2 hl))]; rfl

variable {o : Option ℕ} {c : ℕ} (hF : Framed o s s') (hN : NamesIn s) (hc : o ≠ some c)
theorem Frame.getD_prefix {α : Type} {l l' : List α} (hp : l <+: l') {i : ℕ} (hi : i < l.length) (d : α) :
    l'.getD i d = l.getD i d := by
  obtain ⟨t, rfl⟩ := hp
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
include hF in
theorem Framed.kem {n : ℕ} {x : Coins} (e : s.2.1.kems.getD n [] = List.ofFn x) : s'.2.1.kems.getD n [] = List.ofFn x := by
  by_cases hi : n < s.2.1.kems.length
  · rw [Frame.getD_prefix hF.kems hi]; exact e
  · rw [List.getD_eq_default _ _ (by omega)] at e; simpa using congrArg List.length e
include hF hN
theorem Framed.secrets {l : Link G} {H : Here G} (hl : s.1.1.links[c]? = some l) (h : Secrets s.2.1 l H) : Secrets s'.2.1 l H :=
  ⟨fun j => ⟨(h.sent j).1, (h.sent j).2.imp_left hF.kem⟩,
    h.seeds ▸ List.map_congr_left fun n hn => Frame.getD_prefix hF.names (h.seedsIn n hn) _,
    fun n hn => (h.seedsIn n hn).trans_le hF.names.length_le, h.audited,
    fun j a b e => let y := h.keys j a b e; ⟨(Frame.getD_prefix hF.pairs y.2 _).trans y.1, y.2.trans_le hF.pairs.length_le⟩,
    fun e j hj => (Frame.getD_prefix hF.names (hN c l hl e j hj) _).trans (h.runs e j hj)⟩
include hc
theorem Framed.mirrorE {K : Kem} {p : Paused G β} {rest} (h : MirrorE K s c p rest) : MirrorE K s' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  have u := hF.links c l hc h1
  exact ⟨l, e, a, kf, lock, u.1, h2, hF.secrets hN h1 h3, h4, (u.2.1 e h4).trans h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, fun hn j hj => hF.kem (h18 hn j hj)⟩
theorem Framed.mirrorL {K : Kem} {p : Paused G β} {keep serve} {fin : γ → PostCommit G (Option ReadyBatch)} {rest}
    (h : MirrorL K s c p keep serve fin rest) : MirrorL K s' c p keep serve fin rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, hr⟩ := h
  have u := hF.links c l hc h1
  exact ⟨l, e, a, kf, lock, u.1, h2, hF.secrets hN h1 h3, h4, (u.2.2 e h4).trans h5, hr⟩
theorem Framed.endedL {H : Here G} {keep x} (h : EndedL s c H keep x) : EndedL s' c H keep x := by
  obtain ⟨l, e, a, h1, h2, h3, h4, h5, hr⟩ := h
  have u := hF.links c l hc h1
  exact ⟨l, e, a, u.1, h2, hF.secrets hN h1 h3, h4, (u.2.2 e h4).trans h5, hr⟩
theorem Framed.mirrorEH {K : Kem} {p : Paused G β} {rest} (h : MirrorEH K s c p rest) : MirrorEH K s' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  have u := hF.links c l hc h1
  exact ⟨l, e, a, kf, lock, u.1, h2, hF.secrets hN h1 h3, h4, (u.2.1 e h4).trans h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, fun hn j hj => hF.kem (h18 hn j hj)⟩
theorem Framed.mirrorS {K : Kem} {p : Paused G (Last Bool)} {keep} (h : MirrorS K s c p keep)
    (side : ∀ l e a, s.1.1.links[c]? = some l → l.fast = true → l.runBelow = .inr e → s.1.2.2.2.runs[e]? = some a → l.attempts ≠ 0 → a.party = l.party →
      s'.1.2.2.2.fast.waits.lookup e = s.1.2.2.2.fast.waits.lookup e ∧
        s'.1.2.2.2.fast.marks.lookup (a.party, a.transcript) = s.1.2.2.2.fast.marks.lookup (a.party, a.transcript)) : MirrorS K s' c p keep := by
  obtain ⟨l, e, a, kf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr⟩ := h
  have u := hF.links c l hc h1
  have v := side l e a h1 h9.1 h4 h5 h9.2.2.2.2.2.1 h10.1
  exact ⟨l, e, a, kf, u.1, h2, hF.secrets hN h1 h3, h4, (u.2.2 e h4).trans h5, v.1 ▸ h6, v.2 ▸ h7, h8, h9, h10, hr⟩
/-- A link at which a move does not act stays joined, where the party's share stands. -/
theorem Framed.joined {K : Kem} {ready : γ → Option (OutputShares × ReadyBatch × Bytes)} {p : Paused G (Last γ)} (h : Joined K ready s c p)
    (hs : ∀ v, s.1.2.2.2.share p.H.l.task p.H.l.party = some v → s'.1.2.2.2.share p.H.l.task p.H.l.party = some v)
    (side : ∀ l e a, s.1.1.links[c]? = some l → l.fast = true → l.runBelow = .inr e → s.1.2.2.2.runs[e]? = some a → l.attempts ≠ 0 → a.party = l.party →
      s'.1.2.2.2.fast.waits.lookup e = s.1.2.2.2.fast.waits.lookup e ∧
        s'.1.2.2.2.fast.marks.lookup (a.party, a.transcript) = s.1.2.2.2.fast.marks.lookup (a.party, a.transcript)) :
    Joined K ready s' c p :=
  h.frame (fun _ => hF.mirrorE hN hc) (fun _ => hF.mirrorEH hN hc) (fun _ _ _ _ _ => hF.mirrorL hN hc) (fun _ _ m => hF.mirrorS hN hc m side) hs
end Refine.Helped
