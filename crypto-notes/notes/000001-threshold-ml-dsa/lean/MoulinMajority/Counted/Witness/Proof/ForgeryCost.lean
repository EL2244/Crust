import MoulinMajority.Counted.ForgeryNumbers
import MoulinMajority.Counted.Witness.Proof.ForgeryAll
/-! # Witness: the counts of the rows are met together with the hypotheses, in a setup of three parties -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Forgery.Witness
open Shared.Games Shared.GamesMoulin MoulinMajority
open MoulinMajority.Counted.Witness (Hyps)

theorem counts_met (m : ℕ) (hm : m ≤ 80) : ∃ (G : Setup) (k : Kit G) (D : Cost.Val → PMF ℤ),
    let x : Caps := ⟨2 ^ m, 2 ^ 30, 1 / 2 ^ 1000⟩
    Hyps k D x ∧ Numbers.Within G x m ∧ G.n = 3 ∧ G.maxRuns = 2 ^ 64 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxBatches = 2 ^ 64 ∧ G.maxAttempts = 2 ^ 60 ∧
      k.m = 2 ^ 80 := by
  obtain ⟨G, k, D, a, b, c, d, n, -, e, -, -, H⟩ := claims.1.2.1
  have : 2 ^ m ≤ 2 ^ 80 := Nat.pow_le_pow_right (by decide) hm
  exact ⟨G, k, D, H _ _ (by omega), ⟨by omega, le_rfl, le_rfl⟩, n, a, b, c, d, e⟩
end MoulinMajority.Counted.Forgery.Witness
