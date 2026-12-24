import LargeRobust.Proof.Wire.Ends.Runs

/-! # The record of the board, read from the state of the caller -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinTables (Name Item)
open LargeTables (Profile Listing)
open Core (Third Firm)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {g : Bytes → Out} {key : Key} {s s' : State W} {j : p.Party} {v u : View W}
  {N N' : Names W} {B : Rec W}
attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt

section Down
omit [Fintype W.E]
theorem down_none (h : v.poly = none) : N.down C' v = v := by cases v; cases h; rfl
theorem down_poly : (N.down C' v).poly = none ↔ v.poly = none := by simp [Names.down]
theorem down_up : N.down C' (N.up C' v) = v := by
  obtain ⟨l, t, c, _ | P⟩ := v; exacts [rfl, congrArg (View.mk l t c ∘ some) (add_sub_cancel_right ..)]
theorem up_down : N.up C' (N.down C' v) = v := by
  obtain ⟨l, t, c, _ | P⟩ := v; exacts [rfl, congrArg (View.mk l t c ∘ some) (sub_add_cancel ..)]
theorem down_inj (h : N.down C' v = N.down C' u) : v = u := by rw [← up_down (N := N) (C' := C') (v := v), h, up_down]
theorem down_number : (N.down C' v).number = v.number := by
  obtain ⟨l, t, c, _ | P⟩ := v; exacts [rfl, by simp [View.number, Names.down, through_slot]]
theorem down_more (m : More N N') (h : v.poly ≠ none → Known N v) : N'.down C' v = N.down C' v := by
  by_cases e : v.poly = none; exacts [(down_none e).trans (down_none e).symm, by rw [Names.down, Names.down, m.at (h e)]]
/-- The names that a vote reads are given. -/
def Told (N : Names W) : Vote W → Prop | .burn v | .unlock v => Known N v | .pass v _ => Known N v ∧ N.item (.kit v.kit) ≠ none
theorem downVote_more (m : More N N') {w} (h : Told N w) : N'.downVote C' w = N.downVote C' w := by
  cases w with
  | burn | unlock => simp only [Names.downVote, down_more m fun _ => h]
  | pass => simp only [Names.downVote, down_more m fun _ => h.1, Names.downBit, m.of h.2]
theorem Told.more (m : More N N') {w} (h : Told N w) : Told N' w := by cases w; exacts [m.known h, ⟨m.known h.1, some_up m.item h.2⟩, m.known h]
theorem Good.called_known (h : Good C C' g key s) (e : N.down C' v ∈ s.book.called j) (w : v.poly ≠ none) : Known s.names v :=
  h.later j (N.down C' v) (.inl ⟨e, ((h.sound.views j _ e).2.2.1.third (mt down_poly.1 w)).1⟩)
theorem Good.touched_named (h : Good C C' g key s) {l} (t : s.book.Touched j l) : ∀ z ∈ all l, s.names.item z ≠ none := fun z e =>
  h.items j z fun w => by have := h.sound.gone j l t z e; rw [w] at this; exact this
end Down
theorem vals_down {V} : vals R key V (N.down C' v) = vals R key V v := by simp only [vals, down_number]; rfl
theorem vals_kept {S : Book W} {V V'} (a : S.Sized v.list) (k : Kept S.made V V') : vals R key V' v = vals R key V v := by
  have x := k.attempt v.attempt (a.made _ (attempt_mem a.one)); have y := k.kit v.kit (a.made _ (kit_mem a.one))
  simp only [vals, respond, Vault.value, Vault.Bit, x, y, k.coin _ (a.made _ (coin_mem _))]

def Opened (C C' : Finset p.Party) (s : State W) (o : Opening) (u : View W) : Prop := match o with
  | .second => u ∈ s.book.opened | .third => s.book.Quorum C (.burn (s.names.down C' u)) ∧ u.poly ≠ none
  | .fourth => ∃ P, s.book.Quorum C (.pass (s.names.down C' u) P) | .long => ∃ i, .unlock (s.names.down C' u) ∈ s.book.votes i
variable (R key) in
def Read (s : State W) (y : View W × Names W × Values W) : Prop := y.2.2 = vals R key s.vault y.1 ∧ s.book.Sized y.1.list ∧
  (∀ z ∈ all y.1.list, s.names.item z ≠ none ∧ y.2.1.of z = s.names.of z) ∧ (y.1.toss ≠ none → Known s.names y.1 ∧ y.2.1.at y.1 = s.names.at y.1)
variable (R C C' key) in
structure Rc (s : State W) (B : Rec W) : Prop where
  (who : ∀ v j, j ∈ B.who v ↔ s.names.down C' v ∈ s.book.called j) (read : ∀ y ∈ B.read, Read R key s y)
  (voted : ∀ w, ∀ i ∈ B.voted w, Told s.names w ∧ s.names.downVote C' w ∈ s.book.votes i) (opened : ∀ o u, (o, u) ∈ B.opened → Known s.names u ∧ Opened C C' s o u)
theorem Read.up {y} (h : Read R key s y) (q : Grows s.book s'.book) (m : More s.names s'.names) (k : Kept s.book.made s.vault s'.vault) : Read R key s' y :=
  ⟨h.1.trans (vals_kept h.2.1 k).symm, h.2.1.mono q.made q.committed, fun z e => ⟨some_up m.item (h.2.2.1 z e).1, (h.2.2.1 z e).2.trans (m.of (h.2.2.1 z e).1).symm⟩,
    fun t => ⟨m.known (h.2.2.2 t).1, (h.2.2.2 t).2.trans (m.at (h.2.2.2 t).1).symm⟩⟩
omit [Fintype W.E] in
theorem Opened.up {o} (h : Opened C C' s o u) (kn : Known s.names u) (q : Grows s.book s'.book) (m : More s.names s'.names) : Opened C C' s' o u := by
  cases o <;> simp only [Opened, down_more m fun _ => kn]
  exacts [q.opened h, ⟨h.1.up q, h.2⟩, h.imp fun _ z => z.up q, h.imp fun i => (q.votes i ·)]
namespace Rc
variable (h : Rc R C C' key s B)
include h
theorem rest (q : Grows s.book s'.book) (m : More s.names s'.names) (k : Kept s.book.made s.vault s'.vault) {B' : Rec W}
    (who : ∀ v j, j ∈ B'.who v ↔ s'.names.down C' v ∈ s'.book.called j) (read : ∀ y ∈ B'.read, y ∈ B.read ∨ Read R key s' y)
    (voted : ∀ w, ∀ i ∈ B'.voted w, i ∈ B.voted w ∨ Told s'.names w ∧ s'.names.downVote C' w ∈ s'.book.votes i)
    (opened : ∀ o u, (o, u) ∈ B'.opened → (o, u) ∈ B.opened ∨ Known s'.names u ∧ Opened C C' s' o u) : Rc R C C' key s' B' :=
  ⟨who, fun y e => (read y e).elim (fun z => (h.read y z).up q m k) id, fun w i e => (voted w i e).elim (fun z => let ⟨a, b⟩ := h.voted w i z
      ⟨a.more m, by rw [downVote_more m a]; exact q.votes i b⟩) id, fun o u e => (opened o u e).elim (fun z => let ⟨a, b⟩ := h.opened o u z; ⟨m.known a, b.up a q m⟩) id⟩
theorem who_more (hs : Good C C' g key s) (m : More s.names N) (v j) : j ∈ B.who v ↔ N.down C' v ∈ s.book.called j :=
  (h.who v j).trans ⟨fun e => (down_more m (hs.called_known e)).symm ▸ e, fun e => down_more m (hs.called_known e) ▸ e⟩
/-- The state moves on, and nothing is sent. -/
theorem up (hs : Good C C' g key s) (q : Grows s.book s'.book) (m : More s.names s'.names) (k : Kept s.book.made s.vault s'.vault) (e : s'.book.called = s.book.called) :
    Rc R C C' key s' B := h.rest q m k (fun v j => e ▸ h.who_more hs m v j) (fun _ => .inl) (fun _ _ => .inl) fun _ _ => .inl
theorem done : B.Done C u ↔ (∃ i, s.names.down C' u ∈ s.book.called i) ∧ s.book.Agreed C (s.names.down C' u) :=
  and_congr (exists_congr (h.who u)) (forall₂_congr fun i _ => h.who u i)
omit h in
theorem agrees (h : ∀ y ∈ B.read, Read R key s y) (a : s.book.Sized v.list) : B.Agrees v s.names (vals R key s.vault v) := fun y e l => by
  obtain ⟨x₁, -, x₃, x₄⟩ := h y e
  have at' : y.1.attempt = v.attempt := by rw [View.attempt, View.attempt, l]
  have kt : y.1.kit = v.kit := by rw [View.kit, View.kit, l]
  refine ⟨fun z w => (x₃ z (by rw [l, all_eq a.one]; exact w)).2, by rw [x₁, vals, vals, l], fun t _ c => ⟨?_, by rw [x₁, vals, vals, at', kt, c], ?_⟩, fun w => by rw [x₁, w]⟩
  · have := (x₄ t).2; simp only [Names.at, at', kt, c] at this ⊢; exact this
  · rw [x₁]; simp only [vals, respond, at', c]
variable (hs : Core C C' g key s.book s.vault) (ok : Bounded W C C')
include hs ok
theorem firm (t : u.toss ≠ none) (a : B.Done C u ∨ ∃ o, (o, u) ∈ B.opened) : Firm C s.book u.second := by
  rcases a with a | ⟨o, a⟩
  · obtain ⟨⟨i, e⟩, b⟩ := h.done.1 a; exact hs.firm_agreed (v := s.names.down C' u) e t b
  · have := (h.opened o u a).2
    cases o
    exacts [hs.firm_burn ok (hs.sound.opened u this).1, hs.firm_burn ok (v := s.names.down C' u) this.1, hs.firm_burn ok (v := s.names.down C' u) (hs.pass_burn ok this.choose_spec).1,
      hs.firm_unlock ok (v := s.names.down C' u) this.choose_spec]
theorem third (w : u.poly ≠ none) (a : B.Done C u ∨ ∃ o ≠ .long, (o, u) ∈ B.opened) : Third C s.book (s.names.down C' u) := by
  refine ⟨mt down_poly.1 w, a.imp h.done.1 fun ⟨o, n, a⟩ => ?_⟩
  have := (h.opened o u a).2
  cases o
  exacts [(w (hs.sound.opened u this).2).elim, this.1, (hs.pass_burn ok this.choose_spec).1, (n rfl).elim]
theorem alone (a : Firm C s.book v.second) : B.Alone C v := fun u e t b =>
  have f := h.firm hs ok t b
  hs.firm_one ok a f ⟨_, attempt_mem a.2.2.1.one, (show (head u.list).attempt = (head v.list).attempt from e) ▸ attempt_mem f.2.2.1.one⟩
theorem live (a : Third C s.book (s.names.down C' v)) : B.Live R C v (vals R key s.vault v) := by
  obtain ⟨r, y, c, P, x₁, x₂, x₃, -, x₅, x₆, -⟩ := hs.third_true ok a
  have ag : s.book.Agreed C v.second := ((hs.sound.records _ r x₁).numbered _ x₃).2.1
  obtain ⟨i, m⟩ := hs.sound.signer ok (l := v.list) (x₂ ▸ (hs.sound.records _ r x₁).sized :).card
  refine ⟨mt down_poly.2 a.1, by rw [show v.chal = _ from x₆]; nofun, h.done.2 ⟨⟨i, ag i m⟩, ag⟩, by rw [Rec.TrueCoin, show v.toss = _ from x₅]; rfl,
    fun z => hs.third_open ok a (hs.sound.opened _ (h.opened _ _ z).2).1, fun u e w b => down_inj (hs.third_one ok a (h.third hs ok w b) e)⟩
end Rc

end LargeRobust.Wire.Ends
