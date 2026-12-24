import Refine.Yedoma.Proof.Coordinator.Claims
/-! # The message of a run is that of begin -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical
variable [X : Engine] {c c' : Yedoma.Coordinator}

/-- The group and the noted pair stay. -/
def Noted (c c' : Yedoma.Coordinator) : Prop := c'.group = c.group ∧ c'.books.message = c.books.message
theorem noted_close (f) : Noted c (c.close f) := by
  unfold Coordinator.close
  cases c.live with
  | none => exact ⟨rfl, rfl⟩
  | some l =>
    obtain ⟨_, _, _, _, -, -, -, e⟩ := close_shape (B := c.books) l.request l.kept l.spent f
    exact ⟨rfl, by simp only [Option.elim, e]⟩
theorem noted_start {closes o} (e : Coordinator.start closes c = some (o, c')) : Noted c c' := by
  by_cases k : c.books.message = none ∨ c.live ≠ none
  · rw [start_idle k] at e; cases e; exact ⟨rfl, rfl⟩
  simp only [not_or, not_not] at k
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 k.1
  rw [start_on hm k.2] at e
  split_ifs at e
  · cases e; exact ⟨rfl, rfl⟩
  · simp only [Coordinator.launch, get_bind, reply_bind] at e
    obtain ⟨_ | ⟨s, P⟩, -, e⟩ := e
    · cases e; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, e⟩ := reply_bind.1 e
      cases e; exact ⟨rfl, rfl⟩
theorem take_noted {m o} (e : Coordinator.take m c = some (o, c')) :
    c'.group = c.group ∧ (c'.books.message = c.books.message ∨ c'.books.message = none) := by
  simp only [Coordinator.take, get_bind] at e
  cases hl : c.live with
  | none => rw [hl] at e; cases e; exact ⟨rfl, .inl rfl⟩
  | some l =>
  rw [hl] at e
  dsimp only at e
  split_ifs at e
  · generalize macSums l.request (owned m.val) = o at e
    cases o <;> cases e <;> exact ⟨rfl, .inl rfl⟩
  obtain ⟨⟨_ | replies, relay⟩, -, e⟩ := reply_bind.1 e
  · cases e; exact ⟨rfl, .inl rfl⟩
  obtain ⟨⟨_ | P | _ | _, s⟩, -, e⟩ := reply_bind.1 e
  · cases e; exact ⟨rfl, .inl rfl⟩
  · obtain ⟨⟨_ | _, _⟩, -, e⟩ := reply_bind.1 e
    · cases e; exact ⟨rfl, .inl rfl⟩
    · cases (need_bind.1 e).2; exact ⟨rfl, .inl (spend_message ..)⟩
  · have a := noted_start (c := c.close false) e
    have b := noted_close (c := c) false
    exact ⟨a.1.trans b.1, .inl (a.2.trans b.2)⟩
  · simp only [Coordinator.finish, get_bind, reply_bind, set_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨σ, -, -, rfl⟩ := e
    have b := noted_close (c := { c with live := some { l with script := s, relay }, books.counts.released := c.books.counts.released + 1 }) σ.isNone
    refine ⟨b.1, ?_⟩
    dsimp only
    split_ifs
    exacts [.inl b.2, .inr rfl]

omit X in
theorem begun : SignsBegun := by
  refine fun c => ⟨fun a c' e => ?_, fun E g m σ c' e => ?_⟩
  swap
  · obtain ⟨l, hl, h⟩ := signsValid c c' m σ e
    exact ⟨_, (g.live l hl).2, fun ctx message hd => h ctx message _ hd⟩
  cases a with
  | choose a b => cases e; unfold Coordinator.choose; dsimp only; split_ifs <;> exact ⟨rfl, .inl rfl⟩
  | ask => cases e; exact ⟨rfl, .inl rfl⟩
  | fail => cases e; exact ⟨rfl, .inl rfl⟩
  | discard => cases e; exact ⟨rfl, .inr rfl⟩
  | fields => cases e; exact ⟨rfl, .inl rfl⟩
  | abandon => cases e; exact ⟨(noted_close true).1, .inl (noted_close true).2⟩
  | resume =>
    obtain ⟨⟨o, d⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; have e := e'; clear e'
    exact ⟨(noted_start e).1, .inl (noted_start e).2⟩
  | round m =>
    obtain ⟨⟨o, d⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; have e := e'; clear e'
    simp only [Coordinator.round, run_bind] at e
    obtain ⟨r, t, e, e'⟩ := e
    have a := take_noted e
    cases r <;> cases e'
    · have b := noted_close (c := t) true
      exact ⟨b.1.trans a.1, b.2 ▸ a.2⟩
    · exact a
  | begin ctx message =>
    obtain ⟨⟨o, d⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; have e := e'; clear e'
    simp only [Coordinator.begin, get_bind] at e
    cases hd : digests c.group (bytes ctx.val) (bytes message.val) with
    | none => rw [hd] at e; cases e; exact ⟨rfl, by simp [hd]⟩
    | some k =>
      rw [hd] at e
      have a := noted_start (c := { c.close true with books := { (c.close true).books with message := some k, approved := none } }) e
      exact ⟨a.1.trans (noted_close true).1, by simpa [hd] using a.2⟩
  | request n m =>
    obtain ⟨⟨o, d⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; have e := e'; clear e'
    simp only [Coordinator.request, get_bind] at e
    have k : (c.books.order c.p c.work.isSome n.val (owned m.val)).2.message = c.books.message := by
      unfold Books.order; dsimp only; split_ifs <;> rfl
    generalize c.books.order c.p c.work.isSome n.val (owned m.val) = y at e k
    obtain ⟨_ | o, B⟩ := y
    · cases e; exact ⟨rfl, .inl k⟩
    · obtain ⟨_ | w, -, e⟩ := reply_bind.1 (need_bind.1 ((set_bind ..).symm.trans e)).2 <;> cases e <;> exact ⟨rfl, .inl k⟩
  | batch m =>
    obtain ⟨⟨o, d⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    clear e; have e := e'; clear e'
    simp only [Coordinator.batch, get_bind] at e
    rcases hw : c.work with _ | ⟨_ | w, o⟩ <;> rw [hw] at e
    · cases e; exact ⟨rfl, .inl rfl⟩
    · cases e; exact ⟨rfl, .inl rfl⟩
    obtain ⟨⟨_ | replies, w⟩, -, e⟩ := reply_bind.1 e
    · cases e; exact ⟨rfl, .inl rfl⟩
    obtain ⟨_ | s, -, e⟩ := reply_bind.1 e
    · cases e; exact ⟨rfl, .inl rfl⟩
    dsimp only at e
    split_ifs at e
    · cases e; exact ⟨rfl, .inl rfl⟩
    · cases (need_bind.1 e).2; exact ⟨rfl, .inl (pass_message ..)⟩

end Refine.Yedoma.Proof.Coordinator
