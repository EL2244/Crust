import ExactSeeds.SlotRuns.Statement.Completes
import ExactSeeds.Statement.Whole
/-! # Runs on slots, down to FIPS 204 as written

This joins `SlotRuns.Reduces`, `Protocol.Reduces` and `Further.AsWritten`, for one key. `Statement.Whole` says what the terms are, which
costs are not counted, and when the bound is void. Batches, key generation and streams stay ideal as in `SlotRuns.Statement.Parties`. -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Finset Common Online Fips204 Engine
open Fips204.Fixed (plain toReal advantage runsOut)
open scoped BigOperators

/-- **From slots to the standard.** A forger of the game on slots, while `Q` attempts go on, gives a forger of the standard with at
most `Q + M` requests. -/
def AsWritten : Prop := ∀ (X : Xof) (b : Fips204.Bound) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (strong : Bool)
    (Q L M k : ℕ) (B : G.Forger ρ (plain X b)) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), G.Fits C k →
    (∀ pk, n.Bound (B pk)) → Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let B' := Protocol.toOnline W Γ ρ C Q (G.toValues ρ W C B)
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L B'))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (G.game ρ W C Q strong B) ≤ G.bound n k + S.theta ^ Q * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
/-- **At the design.** The sizes of `Further.AtDesign` and of `RunsBound`, for one key. The forger of the standard may make more than
`2⁶⁴` requests. Terms for batches and for streams from keys or AES are not part of the bound. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (strong brief : Bool) (Q : ℕ)
    (B : G.Forger ρ (plain X .least)) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), G.Fits C (least brief) →
    G.Sized → Γ.σ = design → Γ.f ≤ 12 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 → (∀ pk, n.Bound (B pk)) → n.calls ≤ 2 ^ 128 → n.offers ≤ 2 ^ 128 →
    n.tests ≤ tried brief → n.approvals ≤ 2 ^ 100 →
  let W := plain X .least
  let S := Γ.setting
  let B' := Protocol.toOnline W Γ ρ C Q (G.toValues ρ W C B)
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (toStock W S 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (G.game ρ W C Q strong B) ≤ 1 / 2 ^ margin brief + 1.07 * (hard + premises + 1 / 2 ^ 123)
end ExactSeeds.SlotRuns
