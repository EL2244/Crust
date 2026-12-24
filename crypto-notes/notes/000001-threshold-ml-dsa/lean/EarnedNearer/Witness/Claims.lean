import EarnedNearer.Statement
/-! # Witnesses for the masked sum: the claims on numbers -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset Real Common RimeCapped

/-- The constants of the row for 19 signers in the menu of proofs/rime-earned-nearer.md on groups of five at two bits, with no check: ζ₁ = 0.14, ζ' = 2^-8, a = 384 and d₀ = 2^-57. The error
ε₁ = 2^-1500 and the choice h₀ = 70 below are not the row's, and g₀ = 110 is that of the rows of RimeCapped. They give ε°_n near 2^-12 (computed outside Lean),
where the row's own values give 2^-41 by code/calc/variants/earned_nearer_more_present.py, which also prints the M of the row. -/
def choice : Choice :=
  { ζ := 0.14, ε := 1 / 2 ^ 1500, δ := 0, ζ' := 1 / 2 ^ 8, g0 := 110, a := 384, R := 32, Γ0 := 0, d0 := 1 / 2 ^ 57, p := 0, piece := 0,
    nonce := 0, finer := 0 }
/-- At M = 1.1757, g = 9, t = 3 and ν = 0.03 the constants fit, the clipped mass is small, and γ₃ lies at least eight times under the first
form and four times under the written cost Γ_rel. So the second form counts there. The claim reads this one length, and not the levels of the row. -/
def Gains : Prop := Fit choice 70 1.1757 9 3 ∧ choice.clip 1.1757 0.03 ≤ 1 / 2 ∧
  gamma choice 70 1.1757 9 3 0.03 ≤ 1 / 2 ^ 30 ∧ 1 / 2 ^ 27 ≤ first choice 1.1757 0.03 ∧
  1 / 2 ^ 28 ≤ choice.releaseCost 1.1757 0.03
/-- Under each covariance there is a shift of each length, and each shift has a test in the band (an exact coin, and no sampler). -/
def Live : Prop := ∀ (ι : Type) [Fintype ι] [Nonempty ι] (V : ι → ℝ), (∀ j, 0 < V j) →
  (∀ ν, 0 ≤ ν → ∃ v, len V v = ν) ∧ ∀ d0 M v, 0 ≤ d0 → ∃ p : (ι → ℤ) → ℝ, ∀ y, InBand d0 (theta V M v y) (p y)
end EarnedNearer.Witness
