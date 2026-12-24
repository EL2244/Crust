import MoulinUnaided.Whole.Coins.Counts
noncomputable section
namespace Quantum
theorem apart_le {c δ n γ A B S : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (a : 2 * δ * c * (c + n) * γ ≤ A ^ 2)
    (b : n * (c + n) * γ ≤ B ^ 2) (s : 3 * B ^ 2 + 12 * A * B ≤ S ^ 2) : apart c δ n γ ≤ (2 * A + S) ^ 2 := by
  have a' := Real.sqrt_le_iff.2 ⟨hA, a⟩
  have b' := Real.sqrt_le_iff.2 ⟨hB, b⟩
  have s' : √(3 * √(n * (c + n) * γ) ^ 2 + 6 * (2 * √(2 * δ * c * (c + n) * γ)) * √(n * (c + n) * γ)) ≤ S :=
    Real.sqrt_le_iff.2 ⟨hS, le_trans (by rw [show 12 * A * B = 6 * (2 * A) * B by ring]; gcongr) s⟩
  simp only [apart]
  gcongr
theorem apart_counts {c δ n c' δ' n' γ A B S : ℝ} (c0 : 0 ≤ c) (δ0 : 0 ≤ δ) (n0 : 0 ≤ n) (γ0 : 0 ≤ γ) (hc : c ≤ c')
    (hδ : δ ≤ δ') (hn : n ≤ n') (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (a : 2 * δ' * c' * (c' + n') * γ ≤ A ^ 2)
    (b : n' * (c' + n') * γ ≤ B ^ 2) (s : 3 * B ^ 2 + 12 * A * B ≤ S ^ 2) : apart c δ n γ ≤ (2 * A + S) ^ 2 := by
  have := c0.trans hc
  have := δ0.trans hδ
  have := n0.trans hn
  exact apart_le hA hB hS (le_trans (by gcongr) a) (le_trans (by gcongr) b) s
end Quantum
