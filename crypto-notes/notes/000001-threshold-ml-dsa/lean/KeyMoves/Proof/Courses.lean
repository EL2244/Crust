import KeyMoves.Proof.Hops

/-! # The recorded course of the real world on one table -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {α : Type}

theorem real_keyed_hosts : Hosts (keyed (real D C)) := keyed_hosts (real_hosts D C)
theorem statesOf_history (t : Pos T → Val T) (a : α) {xs ys : List (Act T)} (h : ys <:+ xs) :
    statesOf (a, stateAfter (keyed (real D C)) ({}, 0) t ys, history (keyed (real D C)) ({}, 0) t ys) = states D C (keysAfter D C t xs) t ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have := ih ((List.suffix_cons ..).trans h)
    simp only [statesOf, history, states, List.map_cons] at this ⊢
    rw [this, (keyed_real t h).1]
/-- A recorded course is a list of acts, under the keys at its end. -/
theorem course_val {A : Environment T α} {t b} (e : tabVal t (course D C A) = some b) : ∃ xs,
    b = (b.1, stateAfter (keyed (real D C)) ({}, 0) t xs, history (keyed (real D C)) ({}, 0) t xs) ∧ b.2.1.2 = keysAfter D C t xs ∧
      b.2.1.1 = after D C (keysAfter D C t xs) t xs ∧ statesOf b = states D C (keysAfter D C t xs) t xs := by
  obtain ⟨a, s, l⟩ := b
  obtain ⟨e₁, e₂⟩ := noting_state real_keyed_hosts e
  generalize l.map (·.1) = xs at e₁ e₂
  subst e₁ e₂
  exact ⟨xs, rfl, rfl, (keyed_real t List.suffix_rfl).1, statesOf_history t a List.suffix_rfl⟩

end KeyMoves
