import ExactSeeds.Joined.Statement.Claims
import ExactSeeds.Statement.Whole
/-! # The signer on the engine: the figure at the design

The bound of `AsWritten` with numbers. It takes the least bounds of the standard, 814 passes, `2³⁸` further signatures, the design's
slots and ring sizes, `f ≤ 12`, the caps of `Size`, and `5.14 · 2⁶⁴` attempts. The cap on attempts is a premise of its own, since the caps on
names admit more. No party counts attempts, so a deployment must bound them from outside. The premises and limits in the header of
`Statement.Claims` stand, and the terms for key generation, keys and streams are no part of the figure. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity Fips204
open Fips204.Fixed (plain toReal advantage runsOut)
open Shares (Engine)
open scoped BigOperators

/-- The ring sizes of the design and the caps on counts, for a field of `2ˡ` elements for bits in batches. -/
structure Sized {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (l : ℕ) (n : Counts) : Prop where
  batches : ∀ A, (J A).E.Paired l ∧ (J A).E.Rings l (J A).X.used ∧ n.batch.Capped (J A).X
  runs : G.Sized ∧ n.runs.calls ≤ 2 ^ 128 ∧ n.tests ≤ 2 ^ 80 ∧ n.approvals ≤ 2 ^ 80
  slots : Γ.σ = design ∧ Γ.f ≤ 12

/-- **At the design.** The machinery costs `2⁻¹²⁰` and the test of slots a factor 1.07. The term `hard` holds the standard's
unforgeability and the pseudorandomness of SHAKE256, `premises` holds statistics of the fixed functions, and the computed terms
under the factor sum to less than `2⁻¹²³`. The advantages on SHAKE256 are those of `Q + 2³⁸ + 3` distinguishers, with a minus sign. The
reduction samples the coins of `rule`, a conditional draw, and `Joined.Statement.WrittenDesign` has the form with the written draw. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H)
    (strong : Bool) (Q l : ℕ) (B : Forger J) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    (∀ A, (J A).Fits A C (q ^ 11)) → G.Fits C (q ^ 11) → (∀ pk, Setup.Keeps (B pk) n) → Sized J l n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  let W := plain X .least
  let S := Γ.setting
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (Online.toStock W S 813 (toOnline J h W C Q B)))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game J X.out (matrixOf X.G .least) C Q strong B) ≤ 1 / 2 ^ 120 + 1.07 * (hard + premises + 1 / 2 ^ 123) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.Joined
