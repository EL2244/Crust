import Moulin.Proof.Gate
/-! # The gate: examples and a control -/
namespace Moulin.Gate.Witness

/-- **Sizes.** Among three places each guards the next; among four, place 0 guards 1 and 2, and 2 does not guard 0. -/
def Sizes : Prop := Guards 3 0 1 ∧ Guards 3 1 2 ∧ Guards 3 2 0 ∧ Guards 4 0 1 ∧ Guards 4 0 2 ∧ ¬ Guards 4 2 0
/-- The rule with no guard for opposite pairs. -/
def NoOpposite (N p q : ℕ) : Prop := 1 ≤ (q + N - p) % N ∧ (q + N - p) % N ≤ (N - 1) / 2
/-- **Control: the rule for opposite pairs is needed.** Without it, places 0 and 2 of four have no guard, and both seeds
show on two different requests. -/
def OppositeNeeded : Prop := ∃ (H : Finset (Fin 4)) (d : Fin 4 → ℕ) (sent : Fin 4 → ℕ → Prop),
  (∀ j ∈ H, ∀ x, sent j x → x = d j) ∧ (∀ i ∈ H, sent i (d i) ∧ ∀ j ∈ H, NoOpposite 4 j i → sent j (d i)) ∧
  ∃ i ∈ H, ∃ j ∈ H, d i ≠ d j

theorem sizes : Sizes := by unfold Sizes Guards; decide
theorem oppositeNeeded : OppositeNeeded := by
  refine ⟨{0, 2}, fun i => if i = 0 then 0 else 1, fun j x => x = if j = 0 then 0 else 1, fun _ _ _ h => h,
    fun i hi => ⟨rfl, fun j hj g => ?_⟩, 0, by simp, 2, by simp, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | (revert g; unfold NoOpposite; decide)
end Moulin.Gate.Witness
