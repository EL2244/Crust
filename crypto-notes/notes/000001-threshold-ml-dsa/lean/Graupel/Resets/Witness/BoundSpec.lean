import Graupel.Resets.Statement.Claim
/-! # Graupel under copies: the size of the bound

The figure 2 ^ (-130.91) for the evaluator's error is that of the circuit's noise analysis. The static witness on sizes
(Witness.BoundSpec) shows that the bound rises with each term, and gives its floor. -/
noncomputable section
namespace Graupel.Resets.Sizes

/-- The count is the static count at twice the number of messages. -/
def Same : Prop := ∀ qH M, calls qH M = Graupel.calls qH (2 * M)
/-- With all advantages at 0 and 2 ^ 64 other moves, the bound lies between 2 ^ (-126) and 2 ^ (-125.8) at 2 ^ 128 oracle
calls, and it is at most 2 ^ (-130.8) at 2 ^ 84 oracle calls. The bound of proofs/resets-graupel.md is 2 ^ (-127.7) at 2 ^ 128 calls. -/
def Floor : Prop := let size (qH : ℕ) := bound (calls qH (2 ^ 64)) (2 ^ (-130.91 : ℝ)) 0 0 0
  2 ^ (-126 : ℝ) ≤ size (2 ^ 128) ∧ size (2 ^ 128) ≤ 2 ^ (-125.8 : ℝ) ∧ size (2 ^ 84) ≤ 2 ^ (-130.8 : ℝ)
/-- Control: the bound says nothing once the calls are enough to guess a gate key or an unlock string. -/
def Empty : Prop := 1 ≤ bound (calls (2 ^ 254) 0) 0 0 0 0
def Claims : Prop := Same ∧ Floor ∧ Empty
end Graupel.Resets.Sizes
