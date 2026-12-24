import Graupel.Adaptive.Whole.Statement.Claim
/-! # Graupel under adaptive corruption: the size of the bound

The figure 2 ^ (-130.91) for the evaluator's error is that of the circuit's noise analysis. The static witness on sizes
(Witness.BoundSpec) shows that the bound rises with each term, and gives its floor. -/
noncomputable section
namespace Graupel.Adaptive.Sizes

/-- The bound of the claims for qH oracle calls and M other moves, when no collision is found, the terms on the lattice
problems are 0, and core is the term on key-only forgery. -/
def size (qH M : ℕ) (ε core : ℝ) : ℝ := bound (calls qH M) ε (0 + calls qH M / 2 ^ 256) 0 core
/-- With all advantages at 0 and 2 ^ 64 other moves, the bound lies between 2 ^ (-125.4) and 2 ^ (-125.2) at 2 ^ 128 oracle
calls, and it is at most 2 ^ (-130.8) at 2 ^ 84 oracle calls. -/
def Floor : Prop := 2 ^ (-125.4 : ℝ) ≤ size (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) 0 ∧
  size (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) 0 ≤ 2 ^ (-125.2 : ℝ) ∧ size (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) 0 ≤ 2 ^ (-130.8 : ℝ)
/-- The limit of the claims is this size plus the chance of a collision, if the other advantages are 0. Small in Spec has an
adversary that meets this premise. -/
def Reads : Prop := ∀ (E : Evaluator) (F : Primitives E) T N A rel ε qH M, Falls.Signer.machinery rel (central F T N A) = 0 →
  Falls.Signer.advForgery rel (central F T N A) = 0 → limit F T N A rel ε qH M = advCollision F T N A + size qH M ε 0
/-- Control: the bound says nothing once the calls are enough to guess a key of the PRF. -/
def Empty : Prop := 1 ≤ size (2 ^ 255) 0 0 0
def Claims : Prop := Floor ∧ Reads ∧ Empty
end Graupel.Adaptive.Sizes
