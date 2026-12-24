import Moulin.QStmt
/-! The small terms of the bounds, at two sizes. -/
namespace Threshold.Moulin.Control
/-- With 2^64 queries, 2^30 commands, 2^10 set-ups and starts and 16 key generations, and at the caps with one key generation. -/
theorem small_terms : let γ : Rat := 1 / 2 ^ 256
    16 * seeds (2 ^ 64 + 2 ^ 33 * (2 ^ 30 + 1)) (2 ^ 30) + delta γ (2 ^ 64 + 2 ^ 33 * (2 ^ 30 + 1)) (2 ^ 30) (2 ^ 20) ≤ 1 / 2 ^ 186 ∧
    deltaQ γ (2 ^ 64 + 2 ^ 32 * (2 ^ 30 + 1)) (2 ^ 30) (2 ^ 20) 16 ≤ 1 / 2 ^ 116 ∧
    seeds (2 ^ 120 + 2 ^ 33 * (2 ^ 59 + 1)) (2 ^ 59) + delta γ (2 ^ 120 + 2 ^ 33 * (2 ^ 59 + 1)) (2 ^ 59) (2 ^ 20) ≤ 1 / 2 ^ 130 ∧
    deltaQ γ (2 ^ 120 + 2 ^ 32 * (2 ^ 59 + 1)) (2 ^ 59) (2 ^ 20) 1 ≤ 1 / 2 ^ 4 := by decide +kernel
end Threshold.Moulin.Control
