import Graupel.Reshare.Statement.Range
/-! # Graupel's resharing: witnesses and controls for the range test -/
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset
open scoped ENNReal

/-- A vector with two entries, near Q/5 and Q/13. -/
def tight : Fin 2 → ZMod Q := ![(Q / 5 : ℕ), (Q / 13 : ℕ)]
/-- An added value that moves the weights to the range 0 to 255. -/
def tightBeta : ZMod Q := 128 * (tight 0 + tight 1)

/-- This vector is not nearly short, and it meets the bounds on one test and on forty tests exactly. -/
def Met : Prop := ¬ NearlyShort tight ∧ chance (weights 2) (Passes tight tightBeta) = 65 / 4096 ∧
  chance (vectors 2) (PassesAll tight fun _ _ => tightBeta) = (65 / 4096) ^ 40
/-- The vector 1 meets the bounds on exact tests exactly. -/
def ExactMet : Prop := (fun _ => 1 : Fin 1 → ZMod Q) ≠ 0 ∧
  chance (weights 1) (Vanishes (fun _ => (1 : ZMod Q)) 0) = 2 ^ (-8 : ℝ) ∧
  chance (vectors 1) (VanishesAll (fun _ => (1 : ZMod Q)) fun _ _ => 0) = 2 ^ (-320 : ℝ)

/-- Control: the bound on one test fails at 2^-5.98. -/
def SmallerConstant : Prop := ¬ RangeAt 64 (2 ^ (-5.98 : ℝ))
/-- Control: if an added value may read the weights of its own test, a vector that is not nearly short passes for sure. -/
def OwnVector : Prop := ¬ NearlyShort tight ∧ ∃ beta : Betas Q 2, chance (vectors 2) (PassesAll tight beta) = 1
/-- Control: at the modulus 251 Q, some nonzero vector passes one exact test with chance above 2^-8. -/
def SmallPrime : Prop := ∃ (w : Fin 1 → ZMod (251 * Q)) (beta : ZMod (251 * Q)), w ≠ 0 ∧
  2 ^ (-8 : ℝ) < chance (weights 1) (Vanishes w beta)

end Graupel.Reshare.Range
