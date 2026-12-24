import Sylvanite.Spec.Lemmas.Math.Oracle.Sim
/-!
Splits a query log over a sum of query types into its left and right parts (`left`, `right`); a lookup in either part
equals the tagged lookup in the full log.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
/-! ### Splitting the table -/
namespace Log

/-- The entries of the left summand. -/
def left : Log (Q ⊕ Q') (SumR R R') → Log Q R
  | [] => []
  | ⟨.inl q, r⟩ :: L => ⟨q, r⟩ :: left L
  | ⟨.inr _, _⟩ :: L => left L
/-- The entries of the right summand. -/
def right : Log (Q ⊕ Q') (SumR R R') → Log Q' R'
  | [] => []
  | ⟨.inl _, _⟩ :: L => right L
  | ⟨.inr q, r⟩ :: L => ⟨q, r⟩ :: right L

variable [DecidableEq Q] [DecidableEq Q']

theorem get_left (L : Log (Q ⊕ Q') (SumR R R')) (q : Q) : L.left.get q = L.get (.inl q) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rcases e with ⟨q' | q', r⟩
    · by_cases h : q = q'
      · subst h; rw [left, get_cons_self, get_cons_self]
      · rw [left, get_cons_ne h, get_cons_ne (by simpa using h), ih]
    · rw [left, get_cons_ne (by simp), ih]

theorem get_right (L : Log (Q ⊕ Q') (SumR R R')) (q : Q') : L.right.get q = L.get (.inr q) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rcases e with ⟨q' | q', r⟩
    · rw [right, get_cons_ne (by simp), ih]
    · by_cases h : q = q'
      · subst h; rw [right, get_cons_self, get_cons_self]
      · rw [right, get_cons_ne h, get_cons_ne (by simpa using h), ih]
end Log

end Sylvanite
