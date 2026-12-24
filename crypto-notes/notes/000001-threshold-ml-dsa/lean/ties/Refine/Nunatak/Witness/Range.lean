import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Where the bounds from key generation on pass 1 for one run

Arithmetic on the heuristic of Statement.JoinedLate: MLWE at 181 bits, the advantage linear in the work, and solvers at 2^35 times the forger's
calls. The bounds count 64 signing requests for each call of begin or join.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Collision

/-- The k terms of MLWE for each request, at m calls of begin and join and 2^w calls of the oracles. -/
def mlweTerms (k m w : ℕ) : ℝ := k * (64 * m) * (2 ^ w * 2 ^ 35 / 2 ^ 181)
/-- **At 2^128 calls** these terms reach 1 at 1,366 calls of begin and join in the ordinary game and at 1,024 in the strong one. **At 2^20 such calls** they
reach 1 between 2^118 and 2^119 calls of the oracles, and at 2^118 in the strong game. -/
def Range : Prop := mlweTerms 3 1365 128 < 1 ∧ 1 ≤ mlweTerms 3 1366 128 ∧ mlweTerms 4 1024 128 = 1 ∧
  mlweTerms 3 (2 ^ 20) 118 < 1 ∧ 1 ≤ mlweTerms 3 (2 ^ 20) 119 ∧ mlweTerms 4 (2 ^ 20) 118 = 1
theorem range : Range := by
  unfold Range mlweTerms
  set_option exponentiation.threshold 1000 in norm_num

end Refine.Nunatak.Keygen.Collision
