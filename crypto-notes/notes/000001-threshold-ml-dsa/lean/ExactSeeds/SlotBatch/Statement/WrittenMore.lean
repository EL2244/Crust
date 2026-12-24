import ExactSeeds.SlotBatch.Statement.Written
/-! # The signer on slots: further bounds for the reduction with the written draw

These are four bounds of `Statement.KeyClaims` and `Statement.DeployedClaims` for the reduction of `Statement.Written`, whose limits stand. The
written form of `WholeAsWritten` is the second clause of `WholeRunsStandard` in `Statement.Runs`. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine (Sets)
open Suite
open scoped BigOperators

/-- **The bound of `KeysUnforgeable`.** -/
def WrittenKeys : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (C : Finset G.H) (Q L k r : ℕ) (B : S.Forger) (m : SeedEngine.Setting.Counts) (n : Counts) (ε : ℝ),
    S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k → Suite.Keeps B m n → m.names ≤ r + 1 →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let T := Γ.setting
  let B' := Online.toStock W T L (Protocol.toOnline W Γ (written S.J h) C Q (toWritten S.J h W C (Suite.guess H C r B)))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + ε + G.bound n.runs k
  S.game H C Q false B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) * (each + T.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * T.term (expandA rho))) + Q / 2 ^ 299)) ∧
  S.game H C Q true B ≤ SeedEngine.Setting.bound S.X m k 1 + (r + 1) * (each + T.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm T L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
/-- **The bound of `Deployed`.** -/
def WrittenForAll : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (P : Deployment Γ) (Q L k : ℕ) (n : Counts) (ε : ℝ),
    P.Ok k → (∀ A, (P.J A).term n k ≤ ε) → Γ.σ.delta < 1 → ∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (Protocol.toOnline W Γ (written (P.under C U) h) C Q (toWritten (P.under C U) h W C B))
  W.Pr (game (P.under C U) H expandA C Q false B) ≤ ε + P.G.bound n.runs k + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game (P.under C U) H expandA C Q true B) ≤ ε + P.G.bound n.runs k + S.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm S L (expandA rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
/-- **The bound of `WholeDeployed`.** -/
def WrittenWholeDeployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ)
    (Q L k r pairs apart : ℕ) (δ η ε : ℝ) (m : SeedEngine.Setting.Counts) (n : Counts), I.Fits expandA ∅ k δ apart →
    m.names ≤ r + 1 → (∀ A, reading (I.S.J A) n δ apart ≤ η) → (∀ A, (I.S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound, ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
  let V : World := .plain H expandA
  let Z := Γ.setting
  let B' := Online.toStock V Z L (Protocol.toOnline V Γ (written I'.S.J h) C Q (toWritten I'.S.J h V C (toOne I'.Y I'.T I'.F I'.W H C r B)))
  let first (strong : Bool) := forKeys I'.Y I'.T I'.F I'.W H C Q strong B m pairs δ apart + SeedEngine.Setting.bound I.S.X m k 1
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + I.G.bound n.runs k
  wholeGame I'.Y I'.T I'.F I'.W H C Q false B ≤ first false + (r + 1) * (each + Z.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Z.term (expandA rho))) + Q / 2 ^ 299)) ∧
  wholeGame I'.Y I'.T I'.F I'.W H C Q true B ≤ first true + (r + 1) * (each + Z.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm Z L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **The figure of `WholeDeployedAtDesign`.** -/
def WrittenWholeDeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (I : Installation Γ) (strong brief : Bool) (Q l l' r pairs apart : ℕ)
    (δ η : ℝ) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    I.Fits (matrixOf X.G .least) ∅ (Engine.least brief) δ apart → m.names ≤ r + 1 → (∀ A, reading (I.S.J A) n δ apart ≤ η) →
    I.S.E.Paired l → I.S.E.Rings l I.S.X.used → m.Capped I.S.X → (brief → m.tests ≤ 2 ^ 72) → Sized I.S.J l' n brief →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound, ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
  let V := plain X .least
  let Z := Γ.setting
  let B' := Protocol.toOnline V Γ (written I'.S.J h) C Q (toWritten I'.S.J h V C (toOne I'.Y I'.T I'.F I'.W X.out C r B))
  let A : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V Z 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false A - advantage X .least strong false A (Q + 2 ^ 38) + runsOut X .least strong false A
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm Z 813 else Z.term) (matrixOf X.G .least rho))
  wholeGame I'.Y I'.T I'.F I'.W X.out C Q strong B ≤ forKeys I'.Y I'.T I'.F I'.W X.out C Q strong B m pairs δ apart +
    machinery brief + (r + 1) * (machinery brief + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123)) ∧
  ∀ pk, (A pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.SlotBatch.Joined
