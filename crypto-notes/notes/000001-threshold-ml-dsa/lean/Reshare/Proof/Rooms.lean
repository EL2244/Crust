import Reshare.Statement.Rooms

/-! The invariant of the rule on rooms. -/

set_option linter.unusedSectionVars false
namespace Reshare.Rooms

variable {V S : Type} [DecidableEq S] {holds : V → Finset S}

/-- The string names none or a whole room, and leads to the version that served or to the one that was tried. -/
def Good (st : State V S) (p : Str) : Prop :=
  (∀ r, p = some r → (st.whole r).isSome) ∧ (p.bind st.whole = st.served ∨ (st.tried.isSome ∧ p.bind st.whole = st.tried))

structure Inv (holds : V → Finset S) (st : State V S) : Prop where
  exact : ∀ r v, st.whole r = some v → st.left r = holds v
  good : ∀ c, ∀ p ∈ st.may c, Good st p
  sure : ∃ c p, st.may c = {p}
  idle : ∀ p, st.phase = .idle p → (∀ c, st.may c = {p}) ∧ p.bind st.whole = st.served ∧ st.tried = none ∧
    ∀ r, p ≠ some r → st.left r = ∅
  first : ∀ p c, st.phase = .setting p c false → Good st p ∧ (st.may c = {p} ∨ ∃ q, st.may (!c) = {q})
  last : ∀ p c, st.phase = .setting p c true → st.may (!c) = {p}
  pointed : ∀ p, st.phase = .pointed p → ∀ c, st.may c = {p}

theorem inv_start : Inv holds (start : State V S) := by
  constructor <;> simp [start, Good]

theorem inv_step {st st' : State V S} (h : Inv holds st) (a : Act V) (s : step holds full st a = some st') :
    Inv holds st' := by
  obtain ⟨left, whole, may, phase, served, tried⟩ := st
  obtain ⟨exact, good, sure, idle, first, last, pointed⟩ := h
  cases a <;> rcases phase with p | ⟨p, c, _ | _⟩ | p | _ <;>
    simp only [step, full, if_true, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at s
  case start.down =>
    obtain ⟨m, rfl⟩ := s
    obtain ⟨c', q, e⟩ := sure
    refine ⟨exact, good, ⟨c', q, e⟩, by simp, ?_, by simp, by simp⟩
    rintro _ _ ⟨⟩
    refine ⟨good _ _ m, ?_⟩
    rename_i c p
    cases c <;> cases c' <;> grind
  all_goals
    subst s
    simp only [Phase.idle.injEq, Phase.setting.injEq, Phase.pointed.injEq, reduceCtorEq, forall_eq', and_true, and_false,
      and_imp, forall_apply_eq_imp_iff, Bool.forall_bool, Bool.exists_bool, Good] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Good, State.rest, free, Function.update_apply, Bool.forall_bool, Bool.exists_bool] <;>
      first | grind | (rcases p with _ | _ | _ <;> grind)

theorem inv_run {st st' : State V S} (h : Inv holds st) (as : List (Act V)) (r : run holds full st as = some st') :
    Inv holds st' := by
  induction as generalizing st with
  | nil => cases r; exact h
  | cons a as ih =>
    obtain ⟨mid, s, r⟩ := Option.bind_eq_some_iff.1 r
    exact ih (inv_step h a s) r

theorem claim : Claim := by
  intro V S _ holds moves st r
  have h := inv_run inv_start moves r
  refine ⟨fun p i => ⟨(h.idle p i).2.1, fun x y m => ?_⟩, fun a st' p s i => ?_, fun d => ?_⟩
  · obtain ⟨c, e, -, z⟩ := h.idle p i
    by_cases k : p = some x
    · obtain ⟨v, w⟩ := Option.isSome_iff_exists.1 ((h.good true p (by simp [c])).1 x k)
      exact ⟨v, by rw [← e, k]; exact w, h.exact x v w ▸ m⟩
    · simp [z x k] at m
  · obtain ⟨left, whole, may, phase, served, tried⟩ := st
    cases a <;> rcases phase with q | ⟨q, c, _ | _⟩ | q | _ <;>
      simp only [step, full, if_true, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at s
    case clear.pointed =>
      subst s
      have g := (h.good true q (h.pointed q rfl true ▸ Finset.mem_singleton_self q)).2
      rcases q with _ | x <;> simpa [State.rest] using g
    case start.down => obtain ⟨-, rfl⟩ := s; cases i
    all_goals subst s; cases i
  · obtain ⟨c, p, e⟩ := h.sure
    exact ⟨c, p, e, by simp [run, step, d, e, full, State.rest]⟩

end Reshare.Rooms
