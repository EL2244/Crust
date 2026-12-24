import ExactSeeds.Robust.Statement.JoinReduction
import ExactSeeds.Robust.Statement.JoinQuiet
import RobustTools.Statement.BatchFigures
/-! # The robust signer with batches in rounds: counts, terms and claims

These claims follow step 1 in the proof of Theorem 3 of `proofs/exact-robust.md`, joined to its further steps, for one ideal key with points.
The headers of `Robust/Statement/{JoinParties, Standard, Keys}` list the model and its limits. That the circuits of a design compute the values
of a batch is a premise (`Design.Ok`). Key generation, many keys, disputes on batches, progress and running time are not covered.

* *Two games.* In `game` accounts and answers are real, and a description reads typed values only, and no piece of a key `k_B`. In `quietGame` both
  are simulated. The bounds hold in both games, and no claim leads from real seeds to either. The proof in that file takes the terms for long streams and
  for `k_B` after answers are simulated, so they do not add to the bounds on `game`. No claim holds them, or the terms for seeds, veils and
  signatures on summaries.
* *The cap.* It is a condition of the win, and no party tests it. The coordinator raises the count of attempts by starts alone, so `Q` does
  not count signatures. The step from a cap of `Q/2` at each holder is missing.
* *The oracle.* The reduction reads the calls of the oracle of batches and sets the digest of each call that ends a view, against the last
  clause of Theorem 3. This costs two terms that the theorem does not have, and gives no step toward quantum calls. Its walk along digests is a choice.
* *Cost.* The draws at a spoil, at an opening and for the coins of each batch that goes on are conditional, with no written sampler. So the
  forgers in `Unforgeable`, `AsWritten` and `AtDesign` have no visible cost. Holders and the reduction evaluate descriptions and compare summaries
  as whole functions, which can ask for a search. A reading as cheap is for rules from a list in the profile, compared as bytes.
* *Fewer preparers.* One design gives one code and one family of covers for all batches, and a batch of fewer than all holders sends its
  places unpacked and folds. The premises are shown to be met only for batches of all holders, which one silent holder stops.
* The bounds also hold for parties that never become ready, start no run or answer no honest summary. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common Common.Regularity
open RobustTools (Extra)
open scoped BigOperators

/-- The counts of a program: those of batches; calls of the oracle of runs on names and chains, on commitments and on roots; starts, audits and
replies; roots and lists of runs; calls on summaries, accounts and answers. -/
structure Counts where (batch : Extra.Counts) (chains leaves tops steps roots lists summaries accounts answers : ℕ)

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- A bound on the offers of the reduction. A name takes at most one offer at a draw, so openings are charged to starts. -/
def offers (n : Counts) : ℕ := (n.batch.engine J.E).hashes + 16 * ((n.batch.engine J.E).steps + n.batch.readies)
/-- The counts of the reduction in the game with ideal batches. It repeats the calls of each step and of each list, and asks for no account. -/
def runs (n : Counts) : Engine.Counts :=
  ⟨n.chains + n.steps, n.leaves + Γ.N * n.lists, n.tops + n.lists, 0, n.steps, J.offers n, n.roots, n.lists, 0, 0⟩
/-- The input of a start that the party takes. -/
def taken : (c : J.Calls) → J.Answers c → Option J.E.Name
  | .inr (.start _ x), .batch (.started ..) => some x
  | _, _ => none
variable {J} in
/-- The program keeps to the counts. -/
structure Keeps {α : Type} (B : J.Caller α) (n : Counts) : Prop where
  hashes : B.Calls (fun | .inl (.inl (.inl _)) => true | _ => false) n.batch.hashes
  batchLeaves : B.Calls (fun | .inl (.inl (.inr (.inl (.commit ..)))) => true | _ => false) n.batch.leaves
  batchTops : B.Calls (fun | .inl (.inl (.inr (.inl (.root ..)))) => true | _ => false) n.batch.tops
  latches : B.Calls (fun | .inl (.inl (.inr (.inr _))) => true | _ => false) n.batch.latches
  salts : B.Calls (fun | .inr (.draw _) => true | _ => false) n.batch.salts
  starts : B.Calls (fun | .inr (.start ..) => true | _ => false) n.batch.starts
  batchRoots : B.Calls (fun | .inr (.root ..) => true | _ => false) n.batch.roots
  batchLists : B.Calls (fun | .inr (.list ..) => true | _ => false) n.batch.lists
  rounds : B.Calls (fun | .inr (.round ..) => true | _ => false) n.batch.replies
  readies : B.Calls (fun | .inr (.ready ..) => true | _ => false) n.batch.readies
  names : SeedEngine.Setting.Few J.taken n.batch.names B ∅
  chains : B.Calls (fun | .inl (.inr (.inl (.name _))) | .inl (.inr (.inl (.audit _))) | .inl (.inr (.inl (.chain ..))) => true | _ => false) n.chains
  leaves : B.Calls (fun | .inl (.inr (.inl (.tally (.commit ..)))) => true | _ => false) n.leaves
  tops : B.Calls (fun | .inl (.inr (.inl (.tally (.root ..)))) => true | _ => false) n.tops
  /-- The oracle of runs has calls on summaries that no party uses here, and the program makes none. -/
  apart : B.Calls (fun | .inl (.inr (.inl (.summary _))) => true | _ => false) 0
  steps : B.Calls (fun | .inr (.run ..) | .inr (.audit ..) | .inr (.reply ..) => true | _ => false) n.steps
  roots : B.Calls (fun | .inr (.reply _ _ _ _ (some _) _) => true | _ => false) n.roots
  lists : B.Calls (fun | .inr (.reply _ _ _ _ _ (some _)) => true | _ => false) n.lists
  summaries : B.Calls (fun | .inl (.inr (.inr (.summary _))) => true | _ => false) n.summaries
  accounts : B.Calls (fun | .inr (.account ..) => true | _ => false) n.accounts
  answers : B.Calls (fun | .inr (.answer ..) => true | _ => false) n.answers
/-- The four terms of the step to ideal batches: equal digests of summaries, the bound of batches, equal names, digests and salts, and a guess
of the first coin of a link. -/
def term (n : Counts) : ℝ :=
  let e := n.batch.engine J.E
  ((n.summaries + n.accounts + n.answers : ℕ) : ℝ) ^ 2 / Fintype.card G.Dg + J.extra.bound J.X n.batch 1 +
    3 * ((J.offers n + e.steps + e.salts : ℕ) : ℝ) ^ 2 / Fintype.card J.E.Dg + ((e.hashes + e.steps : ℕ) : ℝ) / Fintype.card J.E.K.Λ
end Setup

/-- The premises on a family of set-ups and a forger: both engines fit, the forger keeps to the counts, and `ε` bounds the four terms and the
bound for runs at each matrix. -/
structure Fits {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (B : Forger J) (n : Counts) (ε ε' : ℝ) : Prop where
  batches : ∀ A, (J A).Fits A
  runs : G.Fits
  keeps : ∀ pk, Setup.Keeps (B pk) n
  term : ∀ A, (J A).term n ≤ ε ∧ G.bound ((J A).runs n) ≤ ε'

/-! ## The claims -/

/-- **A point in memory is the point of its description.** In each state that the game reaches, the store of an honest party is what the
descriptions in its books give on its own seeds. -/
def Described : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (α : Type)
    (B : J.Caller α), J.Fits a.2 → G.Fits →
  ∀ r ∈ (J.batches (aside J.laws (do
      let r ← B.serve (Setup.host H a s hid (Setup.reads hid)) (Setup.State.start J)
      (r.2, ·) <$> Setup.tables))).support, ∀ j ∉ G.corrupt, r.1.known ≠ none →
    r.1.store a s (Setup.reads hid) j =
      Setup.unfold (r.1.party j).books (Setup.hold (r.1.key a s j) (r.2.1, r.2.2, hid.mix (r.1.known.elim hid (·.1))) j)
/-- **The signer with batches in rounds reduces to the game with ideal batches,** in the ordinary and in the strong form, for every function in
place of the hash and of ExpandA. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (cap : ℕ) (strong : Bool) (B : Forger J) (n : Counts) (ε ε' : ℝ), Fits J B n ε ε' →
  let W : World := .plain H expandA
  W.Pr (game J H expandA cap strong B) ≤ W.Pr (G.game (rule J h) W cap strong (toPoints J h W B)) + ε
/-- **The same once accounts and answers are simulated.** -/
def QuietReduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (cap : ℕ) (strong : Bool) (B : Forger J) (n : Counts) (ε ε' : ℝ), Fits J B n ε ε' →
  let W : World := .plain H expandA
  W.Pr (quietGame J H expandA cap strong B) ≤ W.Pr (G.game (rule J h) W cap strong (toPoints J h W B)) + ε
/-- **Forms on a store are forms on descriptions.** So the summary of an honest prover is of degree one in described points. -/
def Unfolds : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (books : List J.Book) (c : Shares.Rg) F,
  F ∈ G.forms (fun _ _ => True) ⊤ c → (fun h => F (Setup.unfold books h)) ∈ J.forms c
/-- The reduction keeps to the counts `Setup.runs`. -/
def Counted : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (pk : Online.Key)
    (α : Type) (B : (J pk.1.2).Caller α) (n : Counts), Setup.Keeps B n → ((J pk.1.2).runs n).Bound (through J h W pk B)
/-- The forger of the online game, through the game with ideal batches and the game over the ideal engine. -/
def toOnline {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (W : World) (Q : ℕ) (B : Forger J) :
    Online.Forger W := Robust.toOnline W Γ (rule J h) G.corrupt Q (G.toValues (rule J h) W (toPoints J h W B))
/-- The game with real accounts and answers, or with simulated ones. -/
def either (quiet : Bool) {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (H : Bytes → Out) (expandA : Rho → Mat) (cap : ℕ) (strong : Bool)
    (B : Forger J) : (World.plain H expandA).Prog Prop := if quiet then quietGame J H expandA cap strong B else game J H expandA cap strong B
/-- **Unforgeability,** in both games. A forger that corrupts at most `f` holders and the coordinator, while at most `Q` attempts go on, gives a forger of the
stock signer with `L + 1` passes and all of `t` given, which asks for at most `Q` signatures. The chance `δ` of an overflow must be under 1. -/
def Unforgeable : Prop := ∀ (quiet : Bool) (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G)
    (h : ∀ A, (J A).D.Sound) (Q L : ℕ) (B : Forger J) (n : Counts) (ε ε' : ℝ), Fits J B n ε ε' → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline J h W Q B)
  W.Pr (either quiet J H expandA Q false B) ≤ ε + ε' + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (either quiet J H expandA Q true B) ≤ ε + ε' + S.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm S L (expandA rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 Fips204.Fixed in
/-- **Down to FIPS 204 as written,** in both games. `ExactSeeds/Statement/Standard` says what the further terms are. -/
def AsWritten : Prop := ∀ (quiet : Bool) (X : Xof) (b : Bound) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
    (strong : Bool) (Q L M : ℕ) (B : Forger J) (n : Counts) (ε ε' : ℝ) (pre : Bytes) (solver : LowBits.Solver),
    Fits J B n ε ε' → Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (Online.toStock W S L (toOnline J h W Q B)))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (either quiet J X.out (matrixOf X.G b) Q strong B) ≤ ε + ε' + S.theta ^ Q *
    (Fixed.chance X b strong false F + derived + hidden +
      (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
open Fips204 Fips204.Fixed in
/-- **At the design,** in both games, with the least bounds of the standard, 814 passes, `2^38` further signatures and `5.14 · 2^64` attempts. So the
forger of the standard may make more than `2^64` requests. The term `ε` has no size here, and `Size` bounds it. -/
def AtDesign : Prop := ∀ (quiet : Bool) (X : Xof) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound)
    (strong : Bool) (Q : ℕ) (B : Forger J) (n : Counts) (ε ε' : ℝ) (pre : Bytes) (solver : LowBits.Solver),
    Fits J B n ε ε' → G.Sized → Γ.σ = design → Γ.f ≤ 12 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 → (∀ A, ((J A).runs n).Usual) →
  let W := plain X .least
  let S := Γ.setting
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (Online.toStock W S 813 (toOnline J h W Q B)))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (either quiet J X.out (matrixOf X.G .least) Q strong B) ≤ ε + (1 / 2 ^ 122 + 1.07 * (hard + premises + 1 / 2 ^ 123))
/-- **Sizes.** Take the sizes and caps of `RobustTools.BatchBound` for batches, `2^64` names among them, with at most `2^100` lists of preimages, the design's sizes for runs,
`2^128` calls of each kind to the oracles of runs and accounts, those that the reduction repeats among them, and `2^100` acts of each kind in runs and accounts. Then
the four terms and the bound for runs sum to less than `2^-119`. Section 5 of `proofs/exact-robust.md` has `2^-121`, where batches and runs share the calls. This bounds the sum
at each matrix, while `Fits` takes the two bounds apart, so `AtDesign` with this claim gives about `2^-118.7`. -/
def Size : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (l : ℕ) (n : Counts), Γ.Valid → J.E.Paired l → J.E.Rings l J.X.rowed →
    Fintype.card J.extra.Salt = 2 ^ 256 → Fintype.card J.extra.Seed = 2 ^ 256 → J.extra.least = q ^ 11 → G.Sized →
  let m : RobustTools.Committing.Counts := ⟨n.batch.leaves, n.batch.tops, n.batch.starts + n.batch.replies, n.batch.roots, n.batch.lists⟩
  (n.batch.engine J.E).Capped J.X → n.batch.roots ≤ 2 ^ 80 → J.extra.commits.tries m ≤ 2 ^ 128 → J.extra.commits.all m ≤ 2 ^ 161 →
  n.batch.latches + Fintype.card J.E.H * n.batch.readies ≤ 2 ^ 128 → n.batch.readies ≤ 2 ^ 100 → (J.runs n).Usual →
  n.summaries ≤ 2 ^ 128 → n.accounts ≤ 2 ^ 100 → n.answers ≤ 2 ^ 100 → J.term n + G.bound (J.runs n) < 1 / 2 ^ 119
/-- **A signed message** is admitted by the profile, and `2f + 1 - |C|` or more honest holders have approved it, whatever the streams and the oracles
give. -/
def Approved : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : J.Caller α), G.Fits → ∀ r ∈ (Setup.play H a s B).support, ∀ m, r.2.Signed m →
  Γ.admits m ∧ 2 * Γ.f + 1 ≤ #G.corrupt + #{j ∉ G.corrupt | m ∈ (r.2.party j).mind.approves}
/-- **A given pair has a signed message.** -/
def GivenSigned : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (a : Rho × Mat) (s : Pair) (α : Type)
    (B : J.Caller α), G.Fits → ∀ r ∈ (Setup.play H a s B).support, ∀ m σ, r.2.Given H a s m σ → r.2.Signed m
end ExactSeeds.Robust.Join
