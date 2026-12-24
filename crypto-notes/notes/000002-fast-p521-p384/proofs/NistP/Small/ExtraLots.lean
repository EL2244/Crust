import NistP.Small.Check.ExtraDecompress
/-! # The bound in `lots` does not matter -/
namespace NistP.Small.Extra

/-- STATUS: each lot takes a point, so any bound from the number of points that are left gives the same lots. -/
theorem lots_enough (lanes : Bool) (count : Nat) : ∀ f g i, count - i ≤ f → count - i ≤ g → lots lanes count f i = lots lanes count g i
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, i, a, _ => by simp [lots, Nat.le_zero.1 a]
  | f + 1, 0, i, _, b => by simp [lots, Nat.le_zero.1 b]
  | f + 1, g + 1, i, a, b => by
    simp only [lots]
    split
    · rfl
    · rw [lots_enough lanes count f g] <;> (repeat' split) <;> simp only [] <;> omega

end NistP.Small.Extra
