import Quantum.Proof.ChainUnderClaims
import Quantum.Proof.WalkValues
/-! # The proved values lie under those that the tables take: proofs -/
noncomputable section
namespace Common.Walk
open Quantum
theorem linkUnder : HashChainUnder := fun z c δ n m ε E hγ hε hE => by
  rw [← link_eq]
  have h := link_le z c δ n ε E hγ hε hE
  have h0 : 0 ≤ linkGain z c δ n ε := by unfold linkGain; positivity
  unfold linkRoot chainByHand
  refine pow_le_pow_left₀ (by positivity) (add_le_add h (Real.sqrt_le_sqrt ?_)) 2
  have := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg ((m : ℝ) * ε))
  linarith
theorem closedUnder : ClosedChainUnder := fun c δ ν n m γ ε hγ hε h => by
  rw [← closed_eq]
  unfold closedChainByHand
  refine pow_le_pow_left₀ ?_ (closed_le c δ ν n m γ ε hγ hε h) 2
  unfold closedRoot; positivity
end Common.Walk
