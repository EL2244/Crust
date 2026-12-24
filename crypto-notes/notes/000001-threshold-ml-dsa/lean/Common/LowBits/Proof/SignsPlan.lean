import Common.LowBits.Proof.Plan
/-! # The plan for the signer's rate of success under a random oracle -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators

/-- The squared length of an integer vector. -/
def energy (v : Vec 6 ℤ) : ℤ := ∑ k, v k ^ 2
/-- The low part of the public vector is at most a quarter longer than on average. -/
def Light (t0 : Vec 6 ℤ) : Prop := energy t0 ≤ 13400000000
/-- Nearly all keys have a light low part. -/
def MostKeysLight : Prop :=
  chance ((unif Mat).bind fun A => Stock.key.map fun s => low (image A s)) (fun t0 => ¬ Light t0) ≤ 1 / 2 ^ 205
/-- The signs of a challenge are independent, so a product with it has at most 49 times the energy on average. -/
def BallMoment : Prop := ∀ t0 : Vec 6 ℤ, 𝔼 o : Out, (energy (scale (sampleInBall o) t0) : ℝ) ≤ 49 * energy t0
def BallZero : Prop := chance (unif Out) (fun o => sampleInBall o = 0) ≤ 1 / 2 ^ 500
/-- An attempt whose challenge comes from `o`, whatever its commitment, signs often if `c t₀` is not long. -/
def FixedChallenge : Prop := ∀ A s mu (o : Out), ShortKey s →
  energy (scale (sampleInBall o) (low (image A s))) ≤ 735400000000 →
  0.00939 - fine A / 2 ≤ chance (attemptLaw (fun _ => o) A s mu) (· ≠ none)
end Common.LowBits
