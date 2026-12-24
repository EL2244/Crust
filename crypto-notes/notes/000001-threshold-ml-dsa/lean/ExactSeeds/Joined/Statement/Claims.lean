import ExactSeeds.Joined.Statement.Reduction
import ExactSeeds.Shares.Statement.Completes
import ExactSeeds.Statement.Standard
import SeedEngine.Statement.Figures
/-! # The signer on the engine: counts, terms and claims

The claims join the machinery of the signer to the stock signer, for one ideal key with points. This is step 1 of Theorem 10 of
`proofs/yedoma.md` without key generation and the terms for keys, together with steps 3 to 6. `Statement.Parties` lists what stays ideal.

The step to ideal batches pays three terms. The first is the bound of the engine. The second pays for two equal values among
names, digests and salts, and for a digest that was hashed before it was drawn. The third pays for a view of a batch that was hashed
to its end before an honest party had sent, which needs a guess of the first coin of the link. The proof in `proofs/yedoma.md` has no such step, since
there the last digest fixes the view of its batch. The last two terms are the price of the form of `Shares`, in which the game draws
the digest.

**Premises and limits.**
* The circuits of a batch are a premise (`Design.Computes`, inside `Setup.Fits`): adders, folds, sorting and trims give the values of
  `Statement.Batch`. `Prep.Statement.Sized` shows that small ones exist, and the set-up in `Witness` runs 32 attempts among nine holders
  with at most `2²⁸` places in 151 rounds between Join and Verdict. There dealers and panels do not turn from place to place, as they do in the design,
  the wiring is not written, two requests parse, and ties modulo 1021 take quotients of 43 bits.
  The claims cap neither the products of a program nor the work for its public coefficients.
* Honest code and the reduction run the picker (`Setup.π`), which may be any function, so a reader must check its cost. Its test
  compares programs. On inputs that parse, the test can be dropped, or the order can be read off the input.
* Theorem 10 says that the reduction neither sets nor reads a call of `H'`. This one keeps both oracles to itself, reads each call of
  the oracle of batches and sets last digests, so that clause is not met.
* `H` is a fixed function that the forger holds, so calls of `H` are not counted. Signatures are judged as values, and second
  encodings in bytes are left out of the game.
* `Q` counts each batch in full once all honest preparers have taken its input, whatever comes of it. The factor `θ^Q` is 1.07 for the
  design's slots up to `5.14 · 2⁶⁴` attempts only, and the terms for the matrix are sized for `f ≤ 12` and a uniform matrix. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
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

/-! ## The claims -/

/-- **The signer on the engine reduces to the game with ideal batches,** in the ordinary and in the strong form, for every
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
/-- **Sizes.** At the ring sizes of the design, with `2¹²⁸` calls of each oracle (those of honest parties among them), `2¹²⁸` salts, `2⁶⁴`
names, `2⁸⁰` tests of each kind, `2³²` digests in a request and `2¹⁶` attempts in a run, the three terms and the bound for runs sum to less
than `2⁻¹²⁰`, where `k = q¹¹` is the size of the least check field. The terms for keys and for streams from AES are not among them, and
by `proofs/yedoma.md` the latter are `2⁻³⁶` to `2⁻³³` at `2⁶⁴` signatures. -/
def Size : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (l : ℕ) (n : Counts), J.E.Paired l → J.E.Rings l J.X.used →
  J.X.rowed ⊆ J.X.used → G.Sized → n.batch.Capped J.X → n.runs.calls ≤ 2 ^ 128 → n.tests ≤ 2 ^ 80 → n.approvals ≤ 2 ^ 80 →
  J.term n (q ^ 11) + G.bound n.runs (q ^ 11) < 1 / 2 ^ 120
/-- **A signed message was approved** by all honest members of a set of approvers, so by at least one honest party, whatever
the engine, the streams and the oracles give. -/
def Approved : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (α : Type) (B : J.Caller α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × J.State => ∀ m, r.2.Signed C m → ∃ S : Finset G.H, #S = Γ.approvers ∧
      (∀ j ∈ S, j ∉ C → m ∈ (r.2.party j).mind.approves) ∧ ∃ j ∈ S, j ∉ C) (Setup.play H C a s B)
end ExactSeeds.Joined
