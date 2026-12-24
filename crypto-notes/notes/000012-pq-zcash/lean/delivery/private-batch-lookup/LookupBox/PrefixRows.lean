import Mathlib.Tactic
/-! The step of Theorem 2 for Files: which rows can hold a key. -/
open Finset
namespace LookupBox.Files
/-- w i is the first word of row i, p a monotone prefix, g the key. The number of rows that start at or below the key lies between
    the number with a smaller prefix and the number with a prefix at most the key's. So for sorted rows, the last row that starts
    at or below the key has the key's prefix or is the row before those that do. -/
theorem prefix_rows (w p : ℕ → ℕ) (R g : ℕ) (hp : Monotone p) :
    #{i ∈ range R | p (w i) < p g} ≤ #{i ∈ range R | w i ≤ g} ∧ #{i ∈ range R | w i ≤ g} ≤ #{i ∈ range R | p (w i) ≤ p g} :=
  ⟨card_le_card (monotone_filter_right _ fun _ _ h => (hp.reflect_lt h).le), card_le_card (monotone_filter_right _ fun _ _ h => hp h)⟩
end LookupBox.Files
