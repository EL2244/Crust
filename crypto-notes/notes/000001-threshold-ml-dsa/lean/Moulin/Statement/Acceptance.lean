import Moulin.Statement.OneBlock
/-! # How often the rejection test accepts

The opened value `v` is uniform (`Verdict.Masked`), so an attempt passes the test with the mean of its chance over `v` and over
the block. The challenge is fixed apart from the nonce, as a fresh value of a random oracle is. An attempt that passes can
still miss, if its response is too long or needs more than 55 hints. Those two chances are not treated here. -/
noncomputable section
namespace Moulin.Acceptance
open Common Finset

/-- The mean of the public probability over a uniform `v`. -/
def publicMean (ρ : Row) : ℝ := (∑ v, publicChance ρ v) / P
/-- The chance that attempt `j` of a uniform block passes the real test, under the key `s` and the challenge `c`. -/
def chance (ρ : Row) (s : Pair) (c : Challenge) (j : Fin 4) : ℝ :=
  (∑ v, OneBlock.mean (OneBlock.passes (Verdict.test ρ s) (v, c) j)) / P

/-- **The public probability.** The computed means are 0.591 and 0.531. -/
def Public : Prop := 0.5885 ≤ publicMean .small ∧ 0.5292 ≤ publicMean .large
/-- **The real test**, under each key that passes the key test and each filtered challenge. -/
def Real : Prop := ∀ s, KeyTest s → ∀ c j, 0.588 ≤ chance .small s c j ∧ 0.529 ≤ chance .large s c j
def Claim : Prop := Public ∧ (OneBlock.RealTest → Real)
end Moulin.Acceptance
