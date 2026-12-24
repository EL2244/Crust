import Graupel.Statement.Quantum
/-! # Graupel: the size of the bounds

The figure 2 ^ (-130.9) for the evaluator's error is that of the circuit's noise analysis. -/
noncomputable section
namespace Graupel.Sizes

/-- The key test passes often, so the bound never divides by 0. -/
def Rate : Prop := 3 / 4 ≤ keyTestRate
/-- Both bounds rise with each term, so upper bounds on the advantages may be put in. -/
def Rising : Prop := ∀ n n' ε ε' a a' b b' c c' : ℝ, 0 ≤ n → 0 ≤ ε → 0 ≤ b → 0 ≤ c → n ≤ n' → ε ≤ ε' → a ≤ a' → b ≤ b' → c ≤ c' →
  bound n ε a b c ≤ bound n' ε' a' b' c' ∧ quantumBound n ε a b c ≤ quantumBound n' ε' a' b' c'
/-- The floor at 2 ^ 84 oracle calls and 2 ^ 64 messages, when all advantages are 0. -/
def Floor : Prop := bound (calls (2 ^ 84) (2 ^ 64)) 0 0 0 0 ≤ 2 ^ (-136.4 : ℝ) ∧
  bound (calls (2 ^ 84) (2 ^ 64)) (2 ^ (-130.9 : ℝ)) 0 0 0 ≤ 2 ^ (-130.8 : ℝ)
/-- The floor holds for every adversary, also for one that asks for no signature, since it is fixed at the caps. -/
def Least : Prop := ∀ n, 0 ≤ n → 2 ^ (-136.6 : ℝ) ≤ bound n 0 0 0 0
/-- An advantage of 2 ^ (-128) against ML-DSA itself loses at most 1.1 bits (LossSpec.Searched sets this value beside searches and prices). -/
def Loss : Prop := bound (calls (2 ^ 84) (2 ^ 64)) (2 ^ (-130.9 : ℝ)) 0 0 (2 ^ (-128 : ℝ)) ≤ 2 ^ (-126.9 : ℝ)
/-- The floor for a quantum adversary with depth times calls plus the classical bound's count up to 2 ^ 120. -/
def QuantumFloor : Prop := quantumBound (2 ^ 120) (2 ^ (-130.9 : ℝ)) 0 0 0 ≤ 2 ^ (-130 : ℝ)
/-- Control: both bounds say nothing once the calls are enough to guess an unlock string. -/
def Empty : Prop := 1 ≤ bound (2 ^ 255) 0 0 0 0 ∧ 1 ≤ quantumBound (2 ^ 252) 0 0 0 0
def Claims : Prop := Rate ∧ Rising ∧ Floor ∧ Least ∧ Loss ∧ QuantumFloor ∧ Empty
end Graupel.Sizes
