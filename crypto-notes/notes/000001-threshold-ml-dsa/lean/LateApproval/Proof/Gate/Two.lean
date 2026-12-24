import LateApproval.Proof.Gate.TwoMoves
import MoulinTables.Proof.Two.Honest.Guided

/-! # Two rounds: what the gate keeps, and the order of the notions -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Toss Item Mark Used)
open MoulinTables.Two MoulinTables.Two.Book
open MoulinTables.Two.Honest (parties around_eq)
variable {p : Profile} {α β : Type} {C C' : Finset p.Party} {Q : ℕ} {B B' : Book p} {G : Gate p.toProfile} {x : Call p} {r : x.Reply}

/-! ## The gate -/
/-- The gate knows the open lists, and each list with an Answer is approved. -/
structure Held (G : Gate p.toProfile) (B : Book p) : Prop where
  called : ∀ j, ∀ v ∈ B.called j, Formed v.list
  lists : ∀ j n o, B.lists j n = some o → Formed o.view.list ∧ G.joined j n = some o.view.list
  given : ∀ j, ∀ v ∈ B.called j, Opening v → ⟨j, v.list, v.list.msg⟩ ∈ G.given
theorem Held.first : Held (p := p) {} {} := ⟨nofun, nofun, nofun⟩
theorem Held.give (h : Held G B) (a) : Held { G with given := insert a G.given } B := ⟨h.called, h.lists, fun j v e o => .inr (h.given j v e o)⟩
theorem Held.same (h : Held G B) (hc : B'.called = B.called) (hl : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) : Held G B' :=
  ⟨hc ▸ h.called, fun j n o e => h.lists j n o (hl j n o e), hc ▸ h.given⟩
theorem joins_none (h : ¬ Answered x r) : door.joins x r = none := by
  cases x <;> first | rfl | (cases r; exacts [rfl, (h trivial).elim])
theorem Held.listing (h : Held G B) {j l} (t : Lists B j l) : Held (G.join (some (j, l))) (B.listing j l) := by
  refine ⟨fun k v e => ?_, fun k n o e => ?_, fun k v e o => ?_⟩
  · rcases (listing_called ..).1 e with e | ⟨-, rfl⟩
    exacts [h.called k v e, t.formed]
  · rw [listing_lists] at e
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z; obtain rfl := Option.some.inj e
      exact ⟨t.formed, by simp [Gate.join]⟩
    · refine ⟨(h.lists k n o e).1, Eq.trans ?_ (h.lists k n o e).2⟩
      by_cases a : k = j
      · subst a; simp only [Gate.join, update_self]; exact update_of_ne (fun b => z ⟨rfl, b⟩) ..
      · simp only [Gate.join, update_of_ne a]
  · rcases (listing_called ..).1 e with e | ⟨-, rfl⟩
    exacts [h.given k v e o, (o rfl).elim]
theorem Held.stepped (h : Held G B) {j n o} (ho : B.lists j n = some o) (w : ¬ G.Waits j n) (toss more) : Held G (stepped B j n o toss more) := by
  obtain ⟨f, g⟩ := h.lists j n o ho
  refine ⟨fun k v e => ?_, fun k m t e => ?_, fun k v e a => ?_⟩
  · rcases (send_called ..).1 e with e | ⟨-, rfl⟩
    exacts [h.called k v e, f]
  · rw [send_lists] at e
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z; obtain rfl := Option.some.inj e
      exact ⟨f, g⟩
    · exact h.lists k m t e
  · rcases (send_called ..).1 e with e | ⟨rfl, rfl⟩
    exacts [h.given k v e a, by_contra fun n => w ⟨_, g, n⟩]
theorem Held.move (h : Held G B) (w : ∀ y ∈ door.opens x, ¬ G.Waits y.1 y.2.1) (m : Moved C B x r B') : Held (G.join (door.joins x r)) B' := by
  cases m with
  | still no s => rw [joins_none no]; exact h.same s.called s.lists
  | listed t => exact h.listing t
  | complete t => exact (h.listing t).same rfl fun _ _ _ => id
  | sent ho => exact h.stepped ho (w _ rfl) ..
  | ready ho => exact (h.stepped ho (w _ rfl) ..).same rfl fun _ _ _ => id
  | asked => exact h.same rfl fun _ _ _ => id
/-- A call that the gate lets pass keeps the invariant, whoever may reclaim. -/
theorem Held.step (h : Held G B) (F : Finset p.Party) (w : ∀ y ∈ door.opens x, ¬ G.Waits y.1 y.2.1) :
    Leaves (fun r => Held (G.join (door.joins x r.1)) r.2) (Book.step C F Q x B) := Ends.mono (step_moved C F Q B x) fun _ => h.move w
theorem Held.kept (h : Held G B) : Kept C B G := by
  refine ⟨h.given, fun msg ⟨v, e, f, ⟨j, hj⟩, a⟩ => ?_⟩
  have t := h.called j v (a j hj)
  exact ⟨v.list, e, t.within, t.size, fun k hk => e ▸ h.given k v (a k hk) fun z => by simp [First, z] at f⟩
theorem held (A : Late p α) : Leaves (fun r => Held r.1.2 r.2) (around C C' Q (door.gated A)) := by
  rw [around_eq]
  exact door.keeps (I := Held) (h := parties C C' Q) (fun _ _ _ i _ => i) (fun a _ _ i => i.give a) (fun _ _ _ i w => i.step C' w) A .first

/-! ## Released messages are signed late -/
theorem leaves_of_stays {T : α → Used → Prop} {c : Code p α} {u} (h : Stays T c u) : Leaves (fun a => ∃ u, T a u) c := by
  induction c generalizing u with
  | ret a => exact ⟨u, h⟩
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x; exacts [fun r => ih r (h r), fun r => ih r (h.2 r)]
/-- All honest signers of the list have answered a first request on one view. -/
def Begun (C : Finset p.Party) (B : Book p) (l : Listing p) : Prop := ∃ v : View p, v.list = l ∧ First v ∧ (l.signers \ C).Nonempty ∧ B.Agreed C v
/-- The invariants of the book, and a list with an open position has begun. -/
structure Good (C C' : Finset p.Party) (B : Book p) : Prop where
  inv : ∃ u, Inv C C' B u
  views : B.Views C
  begun : ∀ n r, B.records n = some r → r.ready ≠ [] ∨ r.passed → Begun C B r.list
theorem Good.sound (h : Good C C' B) : B.Sound C C' := h.inv.choose_spec.sound
theorem Begun.move {l} (h : Begun C B l) (m : Moved C B x r B') : Begun C B' l :=
  let ⟨v, a, b, c, d⟩ := h; ⟨v, a, b, c, fun k e => m.called (d k e)⟩
/-- A view on which all honest signers have answered goes back to a first one. -/
theorem begun_of (h : B.Views C) {l : Listing p} (ne : (l.signers \ C).Nonempty) (τ : Toss) (s : List ℕ) (hs : s ≠ []) (a : B.Agreed C ⟨l, τ, s⟩) :
    Begun C B l := by
  induction s using List.reverseRecOn with
  | nil => exact (hs rfl).elim
  | append_singleton s m ih =>
    by_cases z : s = []
    · exact ⟨_, rfl, by simp [First, z], ne, a⟩
    · exact ih z fun k e => h.before k _ (a k e) s m rfl z

section
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
include ok hC hf
theorem Good.first : Good C C' ({} : Book p) :=
  ⟨⟨{}, .first, rfl, by simp, rfl, nofun, fun _ => rfl, by simp [Book.Asked], by simp, nofun, nofun⟩, .first ok hC hf, nofun⟩
theorem Good.move (h : Good C C' B) (m : Moved C B x r B') (i : ∃ u, Inv C C' B' u) : Good C C' B' := by
  have s := h.sound; have w := h.views
  have old {n t} (e : B.records n = some t) (a : t.ready ≠ [] ∨ t.passed) : Begun C B' t.list := (h.begun n t e a).move m
  have held := i.choose_spec.held
  refine ⟨i, ?_, fun n t e a => ?_⟩
  · cases m with
    | still _ z => exact w.change _ z.called z.lists held fun _ => by rw [z.records]
    | listed t no => exact w.listed s t.signs t.coin t.free rfl rfl rfl rfl (.inl ⟨no, rfl⟩)
    | complete t yes κ =>
      exact w.listed s t.signs t.coin t.free rfl rfl rfl rfl (.inr ⟨yes, s.no_record ok hC hf t.formed t.signs t.coin yes, κ, rfl⟩)
    | sent ho _ no => exact w.step s ho _ _ rfl rfl rfl rfl (.inl ⟨no, rfl⟩)
    | ready ho _ hr yes ht hc => exact w.step s ho _ _ rfl rfl rfl rfl (.inr ⟨_, _, hr, yes, ht, hc, rfl⟩)
    | asked z hr =>
      refine w.change _ rfl (fun _ _ _ => id) held fun l => (congrArg _ (note_records ..)).trans ?_
      split_ifs with y; exacts [by simp [y, hr], rfl]
  · cases m with
    | still _ z => exact old (z.records ▸ e) a
    | listed | sent => exact old e a
    | complete =>
      replace e := (note_records ..).symm.trans e
      split_ifs at e
      · obtain rfl := Option.some.inj e; simp at a
      · exact old e a
    | @ready j n' toss more o r c ho hm hr yes ht hc =>
      rw [note_records] at e
      split_ifs at e; swap; · exact old e a
      obtain rfl := Option.some.inj e
      obtain ⟨rl, -⟩ := w.aligned s ho toss more hr yes ht
      have w' := w.step s ho toss more (B' := (stepped B j n' o toss more).note n' { r with ready := r.ready ++ c }) rfl rfl rfl rfl
        (.inr ⟨_, _, hr, yes, ht, hc, rfl⟩)
      have oc := (w.opened j n' o ho).1
      exact rl ▸ begun_of w' ⟨j, mem_sdiff.2 ⟨(w.called j _ oc).1, s.honest j _ ((s.joined j _ (s.lists j n' o ho).2).1 ▸ Option.some_ne_none _)⟩⟩
        _ _ (by simp) yes
    | asked z hr hc =>
      replace e := (note_records ..).symm.trans e
      split_ifs at e; swap; · exact old e a
      obtain rfl := Option.some.inj e
      have := old hr (.inl fun z => by simp [z] at hc)
      exact this
/-- One call keeps the invariants. -/
theorem Good.step (h : Good C C' B) (x : Call p) : Leaves (fun r => Good C C' r.2 ∧ Moved C B x r.1 r.2) (Book.step C C' Q x B) :=
  Ends.mono (Ends.and (step_moved C C' Q B x) (leaves_of_stays (h.inv.choose_spec.step ok hC hf x))) fun _ e => ⟨h.move ok hC hf e.1 e.2, e.1⟩
theorem good (A : Adversary p α) : Leaves (fun r => Good C C' r.2) (around C C' Q A) := by
  rw [around_eq]
  refine Ends.serve (I := Good C C') (fun x B i => ?_) A (.first ok hC hf)
  rcases x with z | x
  exacts [Ends.fmap _ fun _ => i, Ends.mono (i.step ok hC hf x) fun _ e => e.1]
omit ok hC hf in
theorem Good.late (h : Good C C' B) (msg) : Released B msg → SignedLate C B msg := fun ⟨n, r, e, a, b⟩ =>
  let ⟨v, c, d, f, g⟩ := h.begun n r e (.inr b); ⟨v, c ▸ a, d, c ▸ f, g⟩
/-- With no gate, a released message is signed late. -/
theorem released_late (A : Adversary p α) : Leaves (fun r => ∀ msg, Released r.2 msg → SignedLate C r.2 msg) (around C C' Q A) :=
  Ends.mono (good ok hC hf A) fun _ h => h.late
end

theorem orders : Orders := fun _ _ _ _ _ A ok hC hf =>
  Ends.and (Ends.mono (held A) fun _ h => h.kept) (released_late ok hC hf _)

end LateApproval.Two
