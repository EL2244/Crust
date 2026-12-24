import ExactSeeds.SlotBatch.Statement.DeployedClaims
import ExactSeeds.SlotBatch.Statement.Redraw
import ExactSeeds.Joined.Statement.Written
/-! # The signer on slots: the reduction with the written draw

At each spoil of a batch, the reduction to the stock signer samples the coins of `rule`, which are a conditional draw of the residues of all lines.
`Statement.Redraw` of this folder writes this draw as a program that goes line by line. Here the reduction runs the program, and the bounds
hold with the same terms. These are the claims of `Joined.Statement.Written` and `Joined.Statement.WrittenDesign`, and the change of coins in a
rule is taken from there.

The simulator of the preparation makes uniform draws at each name, and `NameDraw` gives them in the order of this program. The simulators of
the engine run the written sampler at a spoil, for batches (`Setup.sampled`) and for key generation (`Suite.Bench.answer`). So no
draw for batches or key generation is conditional. The step to the stock signer keeps one such draw, a uniform vector with given high bits
(`Statement.Online`), which splits by coefficient.

**Limits.** The reduction is not written to the end. Right inverses of codes, the walk along digests and the test of offers in
`Statement.Reduction`, and the place that takes a digit line are named by their properties. The claims down to FIPS 204 run a solver whose time
is not counted. Routes, pickers and the other rules of a design are free functions, and no step is counted. The written sampler of the
engine also draws a value for each place. No control plays a spoil. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open scoped BigOperators

export ExactSeeds.Joined (recoin reask reanswer retold)

section Written
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
/-- The coins of `rule`, with the program in place of the conditional draw. -/
def lineByLine (z : (rule J h).Z) (m : Made) : PMF (rule J h).Coins :=
  (⟨z.1, ·⟩) <$> (Prep.Design.dealing (h z.1)).written.coins z.2.1 (residues z.2.2 m)
abbrev written : Rule := recoin (rule J h) (lineByLine J h)
/-- The forger over the ideal engine, under this rule. -/
def toWritten (W : World) (C : Finset G.H) (B : Forger J) : Protocol.Forger W Γ (written J h) :=
  retold _ _ W Γ (G.toValues (rule J h) W C (toShares J h W B))
end Written

/-- **The draw at a name** has the distribution of uniform draws and the program. -/
def NameDraw : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (h : J.D.Sound), J.D.Ok → ∀ s rid (R : J.E.Record),
  Prep.opens (J.link h) J.π.reading J.D.A s rid R = do
    let P := R.req.prog
    let r := J.π.reading.req P
    let o ← Batch.openings J.D.batch r; let (k, f, g, ζ) ← Batch.ideal J.D.batch r
    let y : Prep.Page (J.link h) := ⟨o, ← (J.link h).spare P, Classical.arbitrary _, R, false, false⟩
    let start := (y.note _ J.π.reading J.D.A s rid).start (Batch.heldParts (J.π.reading.start (J.ρ h) P R.car) r)
    let ξ ← LowerBounds.Exact.law (Batch.drawAtSpoil start o (o.parts J.D.batch r k f g))
    let κ ← (Prep.Design.dealing h).rest r
    pure { y with a := (J.link h).build P (SeedEngine.Setting.known (s.streams P rid)) y.ε { ξ with mask := ζ } κ }
/-- **The reduction wins as often under both rules,** in each world. -/
def SameDraw : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H)
    (cap : ℕ) (strong : Bool) (B : Forger J), (∀ A, (J A).D.Ok) →
  W.Pr (Protocol.game W Γ (written J h) C cap strong (toWritten J h W C B)) =
    W.Pr (Protocol.game W Γ (rule J h) C cap strong (G.toValues (rule J h) W C (toShares J h W B)))
/-- **The bound of `Unforgeable` holds for the reduction that runs the program.** -/
def WrittenUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (C : Finset G.H) (Q L k : ℕ) (B : Forger J) (n : Counts) (ε : ℝ), Fits J C B n k ε →
    Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B))
  W.Pr (game J H expandA C Q false B) ≤ ε + G.bound n.runs k + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game J H expandA C Q true B) ≤ ε + G.bound n.runs k + S.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm S L (expandA rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 Fips204.Fixed in
/-- **So does the bound of `AsWritten`,** down to FIPS 204. -/
def WrittenStandard : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
    (C : Finset G.H) (strong : Bool) (Q L M k : ℕ) (B : Forger J) (n : Counts) (ε : ℝ) (pre : Bytes) (solver : LowBits.Solver),
    Fits J C B n k ε → Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M
    (Online.toStock W S L (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B))))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (game J X.out (matrixOf X.G b) C Q strong B) ≤ ε + G.bound n.runs k + S.theta ^ Q *
    (Fixed.chance X b strong false F + derived + hidden +
      (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
open Suite SeedEngine.Setup.Setting in
/-- **So does the bound of `WholeUnforgeable`,** for the whole protocol. -/
def WrittenWhole : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn)
    (W : P.Wiring) (C : Finset G.H) (Q L k r q apart : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) →
    G.Fits C k → Y.Reads δ apart → B.Keeps m n q → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let V : World := .plain H expandA
  let U := Γ.setting
  let B' := Online.toStock V U L (Protocol.toOnline V Γ (written S.J h) C Q (toWritten S.J h V C (toOne Y T F W H C r B)))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k
  wholeGame Y T F W H C Q false B ≤ once Y T F W H C Q false B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * U.term (expandA rho))) + Q / 2 ^ 299)) ∧
  wholeGame Y T F W H C Q true B ≤ once Y T F W H C Q true B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm U L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- The figure of `AtDesign` for the reduction that runs the program, and the number of its requests. -/
def Figure (X : Xof) {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H)
    (strong brief : Bool) (Q : ℕ) (B : Forger J) (pre : Bytes) (solver : LowBits.Solver) : Prop :=
  let W := plain X .least
  let S := Γ.setting
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38)
    (Online.toStock W S 813 (Protocol.toOnline W Γ (written J h) C Q (toWritten J h W C B))))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game J X.out (matrixOf X.G .least) C Q strong B) ≤ machinery brief + 1.07 * (hard + premises + 1 / 2 ^ 123) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + 2 ^ 38)
open Fips204 in
/-- **At the design,** under the premises of `AtDesign`. -/
def WrittenAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H)
    (strong brief : Bool) (Q l : ℕ) (B : Forger J) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    (∀ A, (J A).Fits A C (Engine.least brief)) → G.Fits C (Engine.least brief) → (∀ pk, Setup.Keeps (B pk) n) → Sized J l n brief →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 → Figure X J h C strong brief Q B pre solver
open Fips204 in
/-- **For one deployment,** under the premises of `DeployedAtDesign`, for each corrupt set within a set of `f` holders. -/
def WrittenDeployed : Prop := ∀ (X : Xof) (Γ : Profile) (P : Deployment Γ) (strong brief : Bool) (Q l : ℕ) (n : Counts) (pre : Bytes)
    (solver : LowBits.Solver), P.Ok (Engine.least brief) → Sized P.J l n brief → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (C : Finset P.G.H) (U : SeedEngine.Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
    Figure X (P.under C U) h C strong brief Q B pre solver
open Suite SeedEngine.Setup.Setting Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **The whole protocol at the design,** under the premises of `WholeAtDesign`. -/
def WrittenWholeAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (strong brief : Bool) (Q l l' r pairs apart : ℕ) (δ η : ℝ) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts)
    (pre : Bytes) (solver : LowBits.Solver), P.Ok → S.Fits (matrixOf X.G .least) C (Engine.least brief) →
    (∀ A, (S.J A).Fits A C (Engine.least brief)) → G.Fits C (Engine.least brief) → Y.Reads δ apart → B.Keeps m n pairs → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    S.E.Paired l → S.E.Rings l S.X.used → m.Capped S.X → (brief → m.tests ≤ 2 ^ 72) → Sized S.J l' n brief → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  let V := plain X .least
  let U := Γ.setting
  let B' := Protocol.toOnline V Γ (written S.J h) C Q (toWritten S.J h V C (toOne Y T F W X.out C r B))
  let D : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V U 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U 813 else U.term) (matrixOf X.G .least rho))
  wholeGame Y T F W X.out C Q strong B ≤ forKeys Y T F W X.out C Q strong B m pairs δ apart + machinery brief +
    (r + 1) * (machinery brief + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123)) ∧
  ∀ pk, (D pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.SlotBatch.Joined
