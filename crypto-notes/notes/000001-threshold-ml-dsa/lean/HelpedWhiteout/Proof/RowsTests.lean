import HelpedWhiteout.Statement.Rows
import ShortLived.Proof.Draw.Near
/-! # The tests on integers that each row passes -/
namespace HelpedWhiteout.Rows
open ShortLived.Draw

/-- Weights, bits and widths; the budget in both parts, and its tightness; room for a part with an even image. -/
def Ok (m : ℕ) : Prop := (Good (first m) 5 ∧ Good (second m) 4 ∧ 7 ≤ bits m ∧ 100 ≤ norm2 (first m) ∧ 100 ≤ norm2 (second m)) ∧
  (25 * 843554816 * budget m + 100 * 10451575 < 10451575 * 4096 * norm2 (first m) ∧
    25 * 3833856 * budget m + 100 * 105596 < 105596 * 4096 * norm2 (second m) ∧
    105596 * 4096 * norm2 (second m) ≤ 25 * 3833856 * (budget m + 1) + 100 * 105596) ∧
  25 * (2 * (if m ≤ 50 then 2796 else 3959) ^ 2 + 18) ≤ 4096 * norm2 (first m) ∧
  25 * (2 * (if m ≤ 50 then 1785 else 1267) ^ 2 + 18) ≤ 4096 * norm2 (second m)
instance (m : ℕ) : Decidable (Ok m) := by unfold Ok; infer_instance
theorem tests : ∀ m ∈ List.range' 2 99, Ok m := by decide +kernel
theorem ok {m : ℕ} (h1 : 2 ≤ m) (h2 : m ≤ 100) : Ok m := tests m (List.mem_range'_1.2 ⟨h1, by omega⟩)
theorem budgets : [3, 5, 13, 25, 50, 100].map budget = [2929806, 1771517, 675647, 352329, 175686, 88501] := by decide +kernel
end HelpedWhiteout.Rows
