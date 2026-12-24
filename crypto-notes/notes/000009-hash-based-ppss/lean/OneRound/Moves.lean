import OneRound.Plain

/-! The cases of a move. -/

open scoped Classical

namespace OneRound.Scheme.Game.Plain

variable {X : Type} {Y : X → Type} {Server W K : Type} {T : ℕ} {P : Scheme Y Server T W K} {G : P.Game}
  (H : G.Plain) {s : G.Run} {c : G.C} {k : Server}

theorem _root_.OneRound.Scheme.Game.Run.ext_client {s t : G.Run} (h : s.client = t.client)
    (rest : { s with client := t.client } = t := by rfl) : s = t := by rw [← rest, ← h]

theorem request_skip (h : k ∈ G.M) (n req) : H.step s (.request k n req) = (none, s) := ite_eq_left h

theorem request_go (h : k ∉ G.M) (n req) : H.step s (.request k n req) =
    ((H.serve k (.inl n) (s.state k) (s.session k (.inl n)) req).1,
      { s.served k (.inl n) (H.serve k (.inl n) (s.state k) (s.session k (.inl n)) req).2 with
        requests := (k, req, (H.serve k (.inl n) (s.state k) (s.session k (.inl n)) req).1.isSome) :: s.requests }) :=
  ite_eq_right h

theorem deliver_skip (h : s.sent c k = none ∨ k ∈ G.M ∨ s.inbox c k ≠ none) : H.step s (.deliver c k) = (false, s) := by
  simp only [step]
  split
  · rfl
  · exact ite_eq_left (h.resolve_left (by simp [*]))

theorem deliver_go {req} (h : s.sent c k = some req) (h' : ¬ (k ∈ G.M ∨ s.inbox c k ≠ none)) :
    H.step s (.deliver c k) = ((H.serve k (.inr c) (s.state k) (s.session k (.inr c)) req).1.isSome,
      (s.served k (.inr c) (H.serve k (.inr c) (s.state k) (s.session k (.inr c)) req).2).keep c k
        (H.serve k (.inr c) (s.state k) (s.session k (.inr c)) req).1) := by
  simp only [step, h]
  exact ite_eq_right h'

theorem deliver_cases (s : G.Run) (c : G.C) (k : Server) : (s.sent c k = none ∨ k ∈ G.M ∨ s.inbox c k ≠ none) ∨
    ∃ req, s.sent c k = some req ∧ ¬ (k ∈ G.M ∨ s.inbox c k ≠ none) := by
  cases s.sent c k <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', em]

theorem reply_skip (h : ¬ (k ∈ G.M ∧ s.inbox c k = none)) (rep) : H.step s (.reply c k rep) = ((), s) :=
  congrArg (Prod.mk ()) (ite_eq_right h)

theorem reply_go (h : k ∈ G.M ∧ s.inbox c k = none) (rep) : H.step s (.reply c k rep) = ((), s.keep c k (some rep)) :=
  congrArg (Prod.mk ()) (ite_eq_left h)

theorem start_skip (h : s.client c ≠ none) (S) : H.step s (.start c S) = ((), s) := congrArg (Prod.mk ()) (ite_eq_right h)

theorem start_go (h : s.client c = none) (S) :
    H.step s (.start c S) = ((), { s with client := Function.update s.client c (some (P.start S)) }) :=
  congrArg (Prod.mk ()) (ite_eq_left h)

theorem advance_skip (h : s.client c = none ∨ s.Waits c) (m) : H.step s (.advance c m) = ((fun _ => none, none), s) := by
  simp only [step]
  split
  · rfl
  · exact ite_eq_left (h.resolve_left (by simp [*]))

theorem advance_go {now} (h : s.client c = some now) (w : ¬ s.Waits c) (m) : H.step s (.advance c m) =
    (G.seen H.hide (H.next c m now (s.replies c)), s.moved c H.key (H.next c m now (s.replies c))) := by
  simp only [step, h]
  exact ite_eq_right w

theorem advance_cases (s : G.Run) (c : G.C) : (s.client c = none ∨ s.Waits c) ∨ ∃ now, s.client c = some now ∧ ¬ s.Waits c := by
  cases s.client c <;> simp only [true_or, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left', em]

end OneRound.Scheme.Game.Plain
