import KeyMoves.Bytes.Witness.Life

/-! # A changed deal, on the chosen oracles

* `change_refused`: the network adds a value to the cells of one dealer, and the resharing stops.
* `change_stored`: on rings whose check reads no vector the same resharing passes, and three places hold points of another key. `NotLost` has no premise on
  rings, so it covers this frame, and it says nothing of the truth of points.

Each is one run on one choice of keys, coins and tables. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Common
open KeyMoves.Witness (T₀ rings coeffs Lie)

/-- The points of the second committee after the resharing and the repair. -/
def changed (R : Rings T₀) : Net T₀ (List (ℕ × T₀.V)) := do points (rogue P₀) (← moved P₀ (← born P₀).2 R ((1, 1), 0)) (good 1)
theorem change_refused : (realEnd rings (changed rings).go 4096).map (·.1) = some (some none) := by decide +kernel
theorem change_stored : let R : Rings T₀ := { rings with comb := fun _ => 0 }
    ∃ r ∈ realEnd R (changed R).go 4096, ∃ x ∈ r.1.join, ∃ key ∈ (coeffs rings (x.take 2)).head?, key ≠ (5, 7) ∧ Lie F₀.design (com P₀ 1) x key := by
  decide +kernel

end KeyMoves.Bytes.Witness
