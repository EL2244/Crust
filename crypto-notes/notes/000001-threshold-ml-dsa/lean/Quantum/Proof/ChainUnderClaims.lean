import Quantum.Statement.HashChainRules
/-! # The proved values beside values that follow the published proofs

chainByHand and closedChainByHand are the values that one gets by following the proofs of Chung, Fehr, Huang and Liao
step by step. ε is the largest share and E the sum of the shares. The proved values lie under them, the second on a range. -/
noncomputable section
namespace Quantum
open Common
def chainByHand (z : HashChain.Sizes) (ε E c δ n m : ℝ) : ℝ :=
  let A := √(10 * E * δ * c) + ((√(10 * z.R * (z.ν + 2)) + √(10 * z.l * z.ν) / Real.log 2 + √20) * √(δ * c) +
    √(z.ν + 1) * n) * √((c + n) * z.γ)
  (A + √(m * ε + 2 * A * √(m * ε))) ^ 2
def closedChainByHand (ν γ ε c δ n m : ℝ) : ℝ :=
  (√(m * ε + m * (c + n + ν * m) * γ) + 2 * Real.exp 1 * √(10 * δ * c * (c + n) * γ) + Real.exp 1 * c * √(10 * ν * m * γ) +
    n * √(10 * (c + n + ν * m) * γ)) ^ 2
def HashChainUnder : Prop := ∀ (z : HashChain.Sizes) (c δ n m : ℕ) (ε E : ℝ), 0 ≤ z.γ → 0 ≤ ε → ε ≤ E →
  chainBound z ε c δ n m ≤ chainByHand z ε E c δ n m
/-- This is stated only where c + n is at least ν² m / 64. -/
def ClosedChainUnder : Prop := ∀ (c δ ν n m : ℕ) (γ ε : ℝ), 0 ≤ γ → 0 ≤ ε → ν ^ 2 * m ≤ 64 * (c + n) →
  closedChainBound ν γ ε c δ n m ≤ closedChainByHand ν γ ε c δ n m
end Quantum
