import ExactSeeds.Joined.Statement.Written
import ExactSeeds.Joined.Statement.Deployed
/-! # The signer on the engine: the figure at the design, with the written draw

`AtDesign` and `DeployedAtDesign` name a reduction that samples the coins of `rule`, a conditional draw. Here the reduction runs the
program of `Joined.Statement.Written` in its place, and the figure is the same. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity Fips204
open Fips204.Fixed (plain toReal advantage runsOut)
open Shares (Engine)
open scoped BigOperators

/-- The figure of `AtDesign` for the reduction that runs the program, and the number of its requests. -/
def Figure (X : Xof) {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H) (strong : Bool)
    (Q : ℕ) (B : Forger J) (pre : Bytes) (solver : LowBits.Solver) : Prop :=
  let W := plain X .least
  let S := Γ.setting
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38)
    (Online.toStock W S 813 (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B))))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game J X.out (matrixOf X.G .least) C Q strong B) ≤ 1 / 2 ^ 120 + 1.07 * (hard + premises + 1 / 2 ^ 123) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + 2 ^ 38)
/-- **At the design,** under the premises of `AtDesign`. -/
def WrittenAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H)
    (strong : Bool) (Q l : ℕ) (B : Forger J) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    (∀ A, (J A).Fits A C (q ^ 11)) → G.Fits C (q ^ 11) → (∀ pk, Setup.Keeps (B pk) n) → Sized J l n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  Figure X J h C strong Q B pre solver
/-- **For one deployment,** under the premises of `DeployedAtDesign`, for each corrupt set within a set of `f` holders. -/
def WrittenDeployed : Prop := ∀ (X : Xof) (Γ : Profile) (P : Deployment Γ) (strong : Bool) (Q l : ℕ) (n : Counts) (pre : Bytes)
    (solver : LowBits.Solver), P.Ok (q ^ 11) → Sized P.J l n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (C : Finset P.G.H) (U : SeedEngine.Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
    Figure X (P.under C U) h C strong Q B pre solver
end ExactSeeds.Joined
