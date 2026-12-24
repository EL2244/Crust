import ExactSeeds.SlotBatch.Statement.Reduction
import ExactSeeds.SlotRuns.Statement.Completes
import ExactSeeds.Statement.Whole
import SeedEngine.Statement.Figures
/-! # The signer on slots: counts, terms and claims

The claims are those of `Joined.Statement.Claims` and `Joined.Statement.AtDesign`, with the same terms, for batches and runs on slots and one ideal
key with points. The premises and limits in the headers of these files stand. `Statement.Table` has circuits that keep to slots. One
number `k` bounds from below the residues of the rings that batches test and the values that Verdict keeps in runs. So short verdicts in
runs are charged to batches too, and the figure is `2⁻⁸⁶` where proofs/exact-on-slots.md has `2⁻⁸⁷`. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open scoped BigOperators

/-- The counts of a program. On batches they are those of the engine: calls of the oracle, steps, salts, tests and distinct names.
On runs they are calls of the oracle, starts and replies, tests of Verdict and tests of approvals. -/
structure Counts where (batch : SeedEngine.Setting.Counts) (hashes steps tests approvals : ℕ)
/-- A bound on the offers of the reduction. -/
def Counts.offers (n : Counts) : ℕ := n.batch.hashes + 16 * (n.batch.steps + n.batch.tests)
/-- The counts of the reduction in the game with ideal batches. -/
def Counts.runs (n : Counts) : Engine.Counts := ⟨n.hashes, n.steps, n.offers, n.tests, n.approvals⟩

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The input of a start that the party takes. -/
def taken : (c : J.Calls) → J.Answers c → Option J.E.Name
  | .inr (.start _ x), .named .. => some x
  | _, _ => none
variable {J} in
/-- The program keeps to the counts. -/
structure Keeps {α : Type} (B : J.Caller α) (n : Counts) : Prop where
  batchHashes : B.Calls (fun | .inl (.inl _) => true | _ => false) n.batch.hashes
  batchSteps : B.Calls (fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) n.batch.steps
  salts : B.Calls (fun | .inr (.draw _) => true | _ => false) n.batch.salts
  batchTests : B.Calls (fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) n.batch.tests
  names : SeedEngine.Setting.Few J.taken n.batch.names B ∅
  hashes : B.Calls (fun | .inl (.inr _) => true | _ => false) n.hashes
  steps : B.Calls (fun | .inr (.run ..) | .inr (.reply ..) => true | _ => false) n.steps
  tests : B.Calls (fun | .inr (.reply _ _ _ (some _)) => true | _ => false) n.tests
  approvals : B.Calls (fun | .inr (.approved ..) => true | _ => false) n.approvals
/-- The three terms of the step to ideal batches. -/
def term (n : Counts) (k : ℕ) : ℝ :=
  SeedEngine.Setting.bound J.X n.batch k 1 + 3 * ((n.offers + n.batch.steps + n.batch.salts : ℕ) : ℝ) ^ 2 / Fintype.card J.E.Dg +
    ((n.batch.hashes + n.batch.steps : ℕ) : ℝ) / Fintype.card J.E.K.Λ
end Setup

/-- The premises on a family of set-ups, a corrupt set and a forger: both engines fit, the forger keeps to the counts, and `ε` bounds
the three terms at each matrix. -/
structure Fits {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (C : Finset G.H) (B : Forger J) (n : Counts) (k : ℕ) (ε : ℝ) :
    Prop where
  batches : ∀ A, (J A).Fits A C k
  runs : G.Fits C k
  keeps : ∀ pk, Setup.Keeps (B pk) n
  term : ∀ A, (J A).term n k ≤ ε

/-- The caps on counts, and the figure for the machinery, for short verdicts (`brief`) and for whole ones. -/
def Counts.Capped {Γ : Profile} {G : Engine Γ} (n : Counts) (J : Setup Γ G) (brief : Bool) : Prop :=
  n.batch.Capped J.X ∧ n.runs.calls ≤ 2 ^ 128 ∧ n.tests ≤ 2 ^ 80 ∧ n.approvals ≤ 2 ^ 80 ∧
    (brief → n.batch.tests ≤ 2 ^ 72 ∧ n.tests ≤ 7 * 2 ^ 70)
def machinery (brief : Bool) : ℝ := if brief then 1 / 2 ^ 86 else 1 / 2 ^ 120
/-- The ring sizes of the design and the caps on counts, for a field of `2ˡ` elements for bits in batches. -/
structure Sized {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (l : ℕ) (n : Counts) (brief : Bool) : Prop where
  batches : ∀ A, (J A).E.Paired l ∧ (J A).E.Rings l (J A).X.used ∧ n.Capped (J A) brief
  runs : G.Sized
  slots : Γ.σ = design ∧ Γ.f ≤ 12

/-! ## The claims -/

/-- **The signer on slots reduces to the game with ideal batches,** in the ordinary and in the strong form, for every
function in place of the hash and of ExpandA. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (C : Finset G.H) (cap k : ℕ) (strong : Bool) (B : Forger J) (n : Counts) (ε : ℝ), Fits J C B n k ε →
  let W : World := .plain H expandA
  W.Pr (game J H expandA C cap strong B) ≤ W.Pr (G.game (rule J h) W C cap strong (toShares J h W B)) + ε
/-- The reduction keeps to the counts `Counts.runs`. -/
def Counted : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (A : Mat)
    (α : Type) (B : (J A).Caller α) (n : Counts), Setup.Keeps B n → n.runs.Bound (through J h W A B)
/-- The forger of the online game, through the game with ideal batches and the game over the ideal engine. -/
def toOnline {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (W : World) (C : Finset G.H) (Q : ℕ)
    (B : Forger J) : Online.Forger W :=
  Protocol.toOnline W Γ (rule J h) C Q (G.toValues (rule J h) W C (toShares J h W B))
/-- **Unforgeability.** A forger that corrupts at most `f` holders and the coordinator, while at most `Q` attempts go on, gives a
forger of the stock signer with `L + 1` passes and all of `t` given, which asks for at most `Q` signatures. The chance `δ` of an overflow
must be under 1. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (C : Finset G.H) (Q L k : ℕ) (B : Forger J) (n : Counts) (ε : ℝ), Fits J C B n k ε →
    Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline J h W C Q B)
  W.Pr (game J H expandA C Q false B) ≤ ε + G.bound n.runs k + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game J H expandA C Q true B) ≤ ε + G.bound n.runs k + S.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm S L (expandA rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 Fips204.Fixed in
/-- **Down to FIPS 204 as written.** The forger of the game still sees all of `t`, and the forger of the standard sees `t₁` alone.
`Statement.Standard` says what the further terms are. -/
def AsWritten : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
    (C : Finset G.H) (strong : Bool) (Q L M k : ℕ) (B : Forger J) (n : Counts) (ε : ℝ) (pre : Bytes) (solver : LowBits.Solver),
    Fits J C B n k ε → Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (Online.toStock W S L (toOnline J h W C Q B)))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (game J X.out (matrixOf X.G b) C Q strong B) ≤ ε + G.bound n.runs k + S.theta ^ Q *
    (Fixed.chance X b strong false F + derived + hidden +
      (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
/-- **Sizes.** At the ring sizes of the design, with `2¹²⁸` calls of each oracle (those of honest parties among them), `2¹²⁸` salts, `2⁶⁴` names,
`2³²` digests in a request and `2¹⁶` attempts in a run, the three terms and the bound for runs sum to less than `2⁻¹²⁰` with whole verdicts and `2⁸⁰`
tests of each kind. With short verdicts in runs, `7 · 2⁷⁰` tests of Verdict in runs, `2⁷²` tests of Join and Verdict together in batches and `2⁸⁰` tests of
approvals they sum to less than `2⁻⁸⁶`, where the
term for batches is charged at the smaller `k` too. The terms for keys and for streams from AES are not among them. -/
def Size : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (l : ℕ) (n : Counts) (brief : Bool), J.E.Paired l →
  J.E.Rings l J.X.used → J.X.rowed ⊆ J.X.used → G.Sized → n.Capped J brief →
  J.term n (Engine.least brief) + G.bound n.runs (Engine.least brief) < machinery brief
/-- **A signed message was approved** by all honest members of a set of approvers, so by at least one honest party, whatever
the engine, the streams and the oracles give. -/
def Approved : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (α : Type) (B : J.Caller α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × J.State => ∀ m, r.2.Signed C m → ∃ S : Finset G.H, #S = Γ.approvers ∧
      (∀ j ∈ S, j ∉ C → m ∈ (r.2.party j).mind.approves) ∧ ∃ j ∈ S, j ∉ C) (Setup.play H C a s B)
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **At the design.** It takes the least bounds of the standard, 814 passes, `2³⁸` further signatures and `5.14 · 2⁶⁴` attempts. The machinery
costs `2⁻¹²⁰`, or `2⁻⁸⁶` with short verdicts, and the test slots a factor 1.07. The term `hard` holds the standard's
unforgeability and the pseudorandomness of SHAKE256, `premises` holds statistics of the fixed functions, and the computed terms
under the factor sum to less than `2⁻¹²³`. The advantages on SHAKE256 are those of `Q + 2³⁸ + 3` distinguishers, with a minus sign. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (C : Finset G.H)
    (strong brief : Bool) (Q l : ℕ) (B : Forger J) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    (∀ A, (J A).Fits A C (Engine.least brief)) → G.Fits C (Engine.least brief) → (∀ pk, Setup.Keeps (B pk) n) → Sized J l n brief →
    (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  let W := plain X .least
  let S := Γ.setting
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (Online.toStock W S 813 (toOnline J h W C Q B)))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game J X.out (matrixOf X.G .least) C Q strong B) ≤ machinery brief + 1.07 * (hard + premises + 1 / 2 ^ 123) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.SlotBatch.Joined
