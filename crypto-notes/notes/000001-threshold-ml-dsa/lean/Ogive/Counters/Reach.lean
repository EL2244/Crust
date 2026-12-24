import Ogive.Statement.Rows
/-! # The reach of a grid is found under the cap of the search -/
namespace Ogive.Row

/-- A reach under 64 is the least h with (h D)² ≥ 144 V. -/
theorem reach_of_lt (ρ : Row) (h : ρ.reach < 64) : IsLeast {h : ℕ | 144 * ρ.V ≤ (h * ρ.step) ^ 2} ρ.reach := by
  unfold reach at h ⊢
  cases e : (List.range 64).find? fun h => 144 * ρ.V ≤ (h * ρ.step) ^ 2 with
  | none => simp [e] at h
  | some a =>
    obtain ⟨y, -, l⟩ := List.find?_range_eq_some.1 e
    exact ⟨by simpa using y, fun b hb => not_lt.1 fun u => by simpa [show 144 * ρ.V ≤ (b * ρ.step) ^ 2 from hb] using l b u⟩
/-- **Reach.** On each row with a grid the reach is the least h with (h D)² ≥ 144 V among all numbers. -/
theorem reach_least : ∀ ρ ∈ rows ++ Three.wider.map (·.ρ), ρ.L ≠ 0 → IsLeast {h : ℕ | 144 * ρ.V ≤ (h * ρ.step) ^ 2} ρ.reach :=
  have all : ∀ ρ ∈ rows ++ Three.wider.map (·.ρ), ρ.L ≠ 0 → ρ.reach < 64 := by decide +kernel
  fun ρ m l => reach_of_lt ρ (all ρ m l)
end Ogive.Row
