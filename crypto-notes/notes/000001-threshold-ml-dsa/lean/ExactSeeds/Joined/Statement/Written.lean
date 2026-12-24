import ExactSeeds.Joined.Statement.WholeClaims
import ExactSeeds.Statement.Redraw
/-! # The signer on the engine: the reduction with the written draw

At a spoil of a batch, the reduction to the stock signer samples the coins of `rule`, which are a conditional draw of the residues of all
lines. `Statement.Redraw` writes this draw as a program that goes line by line. The two agree on openings and parts that can occur, and
may differ elsewhere. Here the reduction runs the program, and the claims of `Statement.Claims` hold with the same terms.

The simulator of the preparation makes uniform draws at each name, and `NameDraw` gives them in the order of this program. The simulator of the engine for batches runs a written sampler at a spoil (`Setup.sampled`). The simulator of the engine for key
generation keeps its conditional draw at a spoil. No step is counted. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open Protocol (Ask Answer)
open scoped BigOperators

section Coins
variable (ρ : Rule) (coins : ρ.Z → Made → PMF ρ.Coins)
/-- A rule with other coins. -/
def recoin : Rule := { ρ with coins := coins }
/-- Asks and answers are the same under both rules. Only the rule in their type changes. -/
def reask {N : ℕ} : Ask N ρ → Ask N (recoin ρ coins)
  | .approve i m => .approve i m | .name r => .name r | .join i b => .join i b | .go b z x => .go b z x | .spoil b => .spoil b
  | .verdict i b x => .verdict i b x | .start i r => .start i r | .approved i n => .approved i n | .top a => .top a
  | .look r w a x => .look r w a x | .reply i n x => .reply i n x | .closeRun i n => .closeRun i n
  | .closeAttempt i a => .closeAttempt i a | .drop i k x => .drop i k x | .restart i => .restart i
@[inherit_doc reask] def reanswer : Answer (recoin ρ coins) → Answer ρ
  | .refused => .refused | .done => .done | .spoils x => .spoils x | .tops w => .tops w | .value x => .value x
  | .response z => .response z
/-- A forger over the ideal engine, under the rule with other coins. -/
def retold (W : World) (Γ : Profile) (B : Protocol.Forger W Γ ρ) : Protocol.Forger W Γ (recoin ρ coins) := fun pk =>
  let up := call (R := Two W.R fun _ : Ask Γ.N (recoin ρ coins) => Answer (recoin ρ coins))
  (B pk).via fun
    | .inl y => up (.inl y)
    | .inr x => reanswer ρ coins <$> up (.inr (reask ρ coins x))
end Coins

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
end ExactSeeds.Joined
