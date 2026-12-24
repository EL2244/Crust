import Reshare.Statement.Space

/-! The invariant of the rule on space. -/

set_option linter.unusedSectionVars false
namespace Reshare.Space

variable {O B : Type} [Fintype O] [DecidableEq O] [DecidableEq B] {space : O → Finset B}

structure Inv (space : O → Finset B) (st : State O B) : Prop where
  held : ∀ o b, st.block b = some o → st.entry o = .standing ∧ b ∈ space o ∧ st.clean o = false
  apart : ∀ o o', o ≠ o' → bars full (st.entry o) = true → bars full (st.entry o') = true → Disjoint (space o) (space o')
  kept : ∀ o b, st.cause o = false → st.wrote o b = true → st.block b = some o
  told : ∀ o, st.told o = true → st.entry o = .gone
  clean : ∀ o, st.clean o = true → st.cause o = true

theorem inv_start : Inv space (start : State O B) := by
  constructor <;> simp [start, bars]

theorem other {st : State O B} (h : Inv space st) {o o' : O} {b : B} (e : st.entry o = .standing) (m : b ∈ space o)
    (x : st.block b = some o') : o' = o := by
  by_contra ne
  obtain ⟨e', m', -⟩ := h.held o' b x
  exact Finset.disjoint_left.1 (h.apart o' o ne (by simp [e', bars, full]) (by simp [e, bars, full])) m' m

theorem inv_step {st st' : State O B} (h : Inv space st) (a : Act O B) (s : step space full st a = some st') :
    Inv space st' := by
  have oth := @other O B _ _ _ space st h
  obtain ⟨held, apart, kept, told, clean⟩ := h
  have bar : ∀ e, bars full e = true ↔ e = .standing ∨ e = .going := fun e => by cases e <;> simp [bars, full]
  simp only [bar] at apart
  cases a
  case crash => cases s; exact ⟨by grind, by simpa only [bar] using apart, kept, told, by simp⟩
  all_goals
    simp only [step, Option.ite_none_right_eq_some, Option.some.injEq, bar] at s
    obtain ⟨c, rfl⟩ := s
    try simp only [full, forall_const, if_true] at c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [bar, Function.update_apply] <;> grind [Disjoint.symm]

theorem inv_run {st st' : State O B} (h : Inv space st) (as : List (Act O B)) (r : run space full st as = some st') :
    Inv space st' := by
  induction as generalizing st with
  | nil => cases r; exact h
  | cons a as ih =>
    obtain ⟨mid, s, r⟩ := Option.bind_eq_some_iff.1 r
    exact ih (inv_step h a s) r

theorem claim : Claim := by
  intro O B _ _ _ space moves st r o
  have h := inv_run inv_start moves r
  refine ⟨fun t b x => ?_, fun c b w => h.kept o b c w, fun e c => ?_⟩
  · have := (h.held o b x).1
    rw [h.told o t] at this
    cases this
  · simp [run, step, e, c]

end Reshare.Space
