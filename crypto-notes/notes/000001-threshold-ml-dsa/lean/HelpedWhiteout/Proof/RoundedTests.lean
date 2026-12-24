import HelpedWhiteout.Statement.Rounded
import ShortLived.Proof.Draw.Near
/-! # The tests on integers that the row on rung 3 passes -/
namespace HelpedWhiteout.Rounded
open ShortLived.Draw Rows

/-- Weights, bits and widths; the budget in both parts; room for a part with an even image. -/
def Ok (m : ℕ) : Prop := (Good (first m) 5 ∧ Good (second m) 4 ∧ 7 ≤ bits m ∧ 100 ≤ norm2 (first m) ∧ 100 ≤ norm2 (second m)) ∧
  (25 * 299147264 * budget m + 100 * 4089775 < 4089775 * 4096 * norm2 (first m) ∧
    25 * 6911594496 * budget m + 100 * 4053814975 < 4053814975 * 4096 * norm2 (second m)) ∧
  25 * (2 * 7309 ^ 2 + 18) ≤ 4096 * norm2 (first m) ∧ 25 * (2 * 1116 ^ 2 + 18) ≤ 4096 * norm2 (second m)
instance (m : ℕ) : Decidable (Ok m) := by unfold Ok; infer_instance
theorem tests : ∀ m ∈ List.range' 2 127, Ok m := by decide +kernel
theorem ok {m : ℕ} (h1 : 2 ≤ m) (h2 : m ≤ 128) : Ok m := tests m (List.mem_range'_1.2 ⟨h1, by omega⟩)
theorem budgets : [3, 5, 13, 19, 25, 50, 100].map budget = [62379012, 37421646, 14387789, 9843718, 7482714, 3740016, 1869227] := by
  decide +kernel
end HelpedWhiteout.Rounded
