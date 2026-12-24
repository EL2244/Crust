import ExactSeeds.SlotBatch.Statement.Deployed
/-! # The signer on slots: the claims for one deployment -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine (Sets)
open Suite
open scoped BigOperators

/-- **A deployment serves each pair of sets.** The moved set-ups fit, have the same terms and sizes, and read each input as the same
request. Each set of at most `f` holders lies in a set of `f`. -/
def Deploys : Prop := ∀ (Γ : Profile) (P : Deployment Γ) (k : ℕ), P.Ok k →
  (∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 → (toward P.G U).Fits C k ∧ (∀ A, (P.under C U A).Fits A C k ∧
    (∀ n, (P.under C U A).term n k = (P.J A).term n k) ∧
    ∀ x b number, (P.under C U A).request x b number = (P.J A).request x b number) ∧
    ∀ l n brief, Sized P.J l n brief → Sized (P.under C U) l n brief) ∧
  ∀ C : Finset P.G.H, #C ≤ Γ.f → ∃ U : Sets P.G.H Γ.f, C ⊆ U.1
/-- **Unforgeability for one deployment.** The bound of `Unforgeable` holds for each corrupt set within a set of `f` holders, with terms
for batches and runs that read the deployment alone. -/
def Deployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (P : Deployment Γ) (Q L k : ℕ) (n : Counts) (ε : ℝ),
    P.Ok k → (∀ A, (P.J A).term n k ≤ ε) → Γ.σ.delta < 1 → ∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline (P.under C U) h W C Q B)
  W.Pr (game (P.under C U) H expandA C Q false B) ≤ ε + P.G.bound n.runs k + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game (P.under C U) H expandA C Q true B) ≤ ε + P.G.bound n.runs k + S.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm S L (expandA rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **One deployment at the design.** The figure of `AtDesign` holds for each corrupt set within a set of `f` holders. -/
def DeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (P : Deployment Γ) (strong brief : Bool) (Q l : ℕ) (n : Counts) (pre : Bytes)
    (solver : LowBits.Solver), P.Ok (Engine.least brief) → Sized P.J l n brief → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
  let W := plain X .least
  let S := Γ.setting
  let B' := toOnline (P.under C U) h W C Q B
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (Online.toStock W S 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game (P.under C U) X.out (matrixOf X.G .least) C Q strong B) ≤ machinery brief + 1.07 * (hard + premises + 1 / 2 ^ 123) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + 2 ^ 38)
/-- **The same for the whole protocol.** The moved data meet all premises and have the same sizes. The terms for the engine in key
generation and for batches are those of the deployment, and the prices of reading are no larger. -/
def WholeDeploys : Prop := ∀ (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ) (k apart : ℕ) (δ : ℝ),
    I.Fits expandA ∅ k δ apart → ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  I'.Fits expandA (I.holders D) k δ apart ∧ (∀ m, SeedEngine.Setting.bound I'.S.X m k 1 = SeedEngine.Setting.bound I.S.X m k 1) ∧
  (∀ m c, I'.S.E.readCost m c δ apart ≤ I.S.E.readCost m c δ apart) ∧
  (∀ A n, (I'.S.J A).term n k = (I.S.J A).term n k ∧ reading (I'.S.J A) n δ apart ≤ reading (I.S.J A) n δ apart) ∧
  (∀ l n brief, Sized I.S.J l n brief → Sized I'.S.J l n brief) ∧
  ∀ l m, I.S.E.Paired l ∧ I.S.E.Rings l I.S.X.used ∧ SeedEngine.Setting.Counts.Capped m I.S.X →
    I'.S.E.Paired l ∧ I'.S.E.Rings l I'.S.X.used ∧ SeedEngine.Setting.Counts.Capped m I'.S.X
/-- **The form of Theorem 5, for one deployment.** The bound of `WholeUnforgeable` holds for each set of corrupt parties whose holders lie in a set
of `f`. All terms but the chance of the stock forger and those for KEM, set-up, `F` and reading in key generation read the deployment
alone. -/
def WholeDeployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ)
    (Q L k r pairs apart : ℕ) (δ η ε : ℝ) (m : SeedEngine.Setting.Counts) (n : Counts), I.Fits expandA ∅ k δ apart →
    m.names ≤ r + 1 → (∀ A, reading (I.S.J A) n δ apart ≤ η) → (∀ A, (I.S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound, ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
  let V : World := .plain H expandA
  let Z := Γ.setting
  let B' := Online.toStock V Z L (toOnline I'.S.J h V C Q (toOne I'.Y I'.T I'.F I'.W H C r B))
  let first (strong : Bool) := forKeys I'.Y I'.T I'.F I'.W H C Q strong B m pairs δ apart + SeedEngine.Setting.bound I.S.X m k 1
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + I.G.bound n.runs k
  wholeGame I'.Y I'.T I'.F I'.W H C Q false B ≤ first false + (r + 1) * (each + Z.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Z.term (expandA rho))) + Q / 2 ^ 299)) ∧
  wholeGame I'.Y I'.T I'.F I'.W H C Q true B ≤ first true + (r + 1) * (each + Z.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm Z L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **One deployment at the design.** The figure of `WholeAtDesign` holds for each such set. -/
def WholeDeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (I : Installation Γ) (strong brief : Bool) (Q l l' r pairs apart : ℕ)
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
  let B' := toOnline I'.S.J h V C Q (toOne I'.Y I'.T I'.F I'.W X.out C r B)
  let A : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V Z 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false A - advantage X .least strong false A (Q + 2 ^ 38) + runsOut X .least strong false A
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm Z 813 else Z.term) (matrixOf X.G .least rho))
  wholeGame I'.Y I'.T I'.F I'.W X.out C Q strong B ≤ forKeys I'.Y I'.T I'.F I'.W X.out C Q strong B m pairs δ apart +
    machinery brief + (r + 1) * (machinery brief + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123)) ∧
  ∀ pk, (A pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.SlotBatch.Joined
