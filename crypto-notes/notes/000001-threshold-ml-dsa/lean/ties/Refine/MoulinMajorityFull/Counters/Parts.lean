import Refine.MoulinMajorityFull.RelayCost.Statement
/-! # The counter of the relay's parser

Since each part occupies at least one byte, the bytes end before a count equal to their number does. -/
namespace Refine.MoulinMajorityFull.Counters
open Common

/-- The parser cuts the same parts at each count from the length in bytes on. -/
theorem cutParts_same : ∀ (n n' : ℕ) (d : Bytes), d.length ≤ n → d.length ≤ n' → Plain.cutParts n d = Plain.cutParts n' d := by
  intro n
  induction n with
  | zero => intro n' d h _; obtain rfl : d = [] := List.eq_nil_of_length_eq_zero (by omega); cases n' <;> rfl
  | succ n ih =>
    intro n' d h h'
    match n', d with
    | 0, [] | _ + 1, [] => rfl
    | 0, _ :: _ => simp at h'
    | n' + 1, b :: d =>
      simp only [Plain.cutParts]
      rw [ih n' _ (by simp at h ⊢; omega) (by simp at h' ⊢; omega)]
end Refine.MoulinMajorityFull.Counters
