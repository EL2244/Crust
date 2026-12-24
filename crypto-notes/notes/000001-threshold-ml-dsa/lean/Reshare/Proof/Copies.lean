import Reshare.Statement.Copies

/-! Each record that holds the secret or names a copy is named by an earlier one. -/

namespace Reshare.Copies

structure Inv (st : State) : Prop where
  parent : ∀ q, q ≠ 0 → (st.holds q = true ∨ ∃ r, r ∈ st.names q) → ∃ p, p < q ∧ q ∈ st.names p
  told : st.told = true → ∀ p, st.holds p = false

theorem clear {st : State} (h : Inv st) (a : st.holds 0 = false) (b : st.names 0 = ∅) (q : ℕ) :
    st.holds q = false ∧ ∀ r, r ∉ st.names q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases z : q = 0
    · simp [z, a, b]
    · by_contra n
      obtain ⟨p, l, m⟩ := h.parent q z (by grind)
      exact (ih p l).2 q m

theorem inv_step {st st' : State} (h : Inv st) (a : Act) (s : step full st a = some st') : Inv st' := by
  have c := clear h
  obtain ⟨parent, told⟩ := h
  cases a <;> simp only [step, full, Option.ite_none_right_eq_some, Option.some.injEq, forall_const] at s
  case crash => subst s; exact ⟨parent, told⟩
  case start => subst s; exact ⟨parent, told⟩
  case unname p q =>
    obtain ⟨t, rfl⟩ := s
    refine ⟨fun x z k => ?_, told⟩
    have old : st.holds x = true ∨ ∃ r, r ∈ st.names x := k.imp id fun ⟨r, m⟩ => ⟨r, by grind⟩
    obtain ⟨y, l, m⟩ := parent x z old
    exact ⟨y, l, by grind⟩
  all_goals
    obtain ⟨t, rfl⟩ := s
    constructor <;> simp only [Function.update_apply] <;> grind

theorem inv_run {st st' : State} (h : Inv st) (as : List Act) (r : run full st as = some st') : Inv st' := by
  induction as generalizing st with
  | nil => cases r; exact h
  | cons a as ih =>
    obtain ⟨mid, s, r⟩ := Option.bind_eq_some_iff.1 r
    exact ih (inv_step h a s) r

theorem claim : Claim := fun moves _ r => (inv_run ⟨by simp [start], by simp [start]⟩ moves r).told

end Reshare.Copies
