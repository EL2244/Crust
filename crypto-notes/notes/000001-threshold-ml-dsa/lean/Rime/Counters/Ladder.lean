import Rime.Model.Sampler
/-! # The height of the sampler's ladder

The model looks for the height among 64 values. For a variance with a numerator of at most 128 bits the search finds the least height,
as the specification requires. -/
namespace Rime.Lemmas.Sampler
/-- The height is the least `j` with `num ≤ 496 * 4 ^ j * den`. -/
theorem ladderJ_least (num den : ℕ) (hd : 0 < den) (hn : num < 2 ^ 128) : IsLeast {j | num ≤ 496 * 4 ^ j * den} (ladderJ num den) := by
  have top : num ≤ 496 * 4 ^ 63 * den := (hn.le.trans (by norm_num)).trans (Nat.le_mul_of_pos_right _ hd)
  unfold ladderJ
  cases e : (List.range 64).find? fun j => decide (num ≤ 496 * 4 ^ j * den) with
  | none => exact absurd top (by simpa using List.find?_eq_none.1 e 63 (by simp))
  | some j =>
    have := List.find?_range_eq_some.1 e
    exact ⟨by simpa using this.1, fun i hi => not_lt.1 fun l => by simpa [show num ≤ 496 * 4 ^ i * den from hi] using this.2.2 i l⟩
end Rime.Lemmas.Sampler
