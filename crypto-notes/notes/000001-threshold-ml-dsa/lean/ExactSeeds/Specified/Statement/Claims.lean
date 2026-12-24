import ExactSeeds.Specified.Statement.Reduction
import ExactSeeds.Joined.Statement.WholeCalls
import ExactSeeds.Joined.Statement.AtDesign
/-! # The whole protocol on the engine as specified: counts, prices and claims

The claims have the form of Theorem 10 of `proofs/yedoma.md`, with the terms for the set-up, for `F` and for the layouts of the specification. The game is
no instance of the specification, and `Statement.Game` lists why. `Statement.Met` says that the premises can be met, `Signs` that a signature comes out, and
`Played` that the game can be won.

**What the bound leaves open.**
* *The factor.* It counts the inputs `r + 1` that honest parties take for key generation, and it multiplies the terms under a key. The coordinator sets it, no party
  counts it, and a deployment must cap it from outside. The computed terms of `AtDesign` are about `2⁻¹¹⁹` at one input and `2⁻⁵⁶` at `2⁶⁴` (`Statement.Further`). No
  form here counts runs in place of inputs.
* *Terms with no figure.* These are `hard` and `premises` in the bracket of `AtDesign`, and the terms of solvers for the KEM, for pair keys, for `F` and for the cipher. The KEM and pair keys have one term for each run and peer,
  and the section "Terms and work" of `SeedEngine.Specified.Statement.Whole` counts them and says what a search for a secret of 256 bits gives. `Statement.Further`
  gives figures for the rest of the set-up. At `2⁶⁴` runs the term for failures of the KEM is `2⁻¹⁰⁵`.
* *Long streams.* With AES their squares are the largest computed terms. `Long` counts each ask to start, and each label of a seed at the length of the longest stream.
  At three parts of `2²²` blocks and 32 attempts this is under `2⁻¹⁴` at `2⁶⁴` starts of each kind (`Met`), fewer than the cap on attempts needs when nine
  honest holders prepare each batch, and by a count by hand it passes 1 from `2⁷⁹` starts, or sooner if
  each value takes spare blocks. `Statement.ByUse` gives `2⁻¹⁷` at the cut of `Met` and `2⁶⁶` starts, which cover this cap. The figures of `proofs/yedoma.md`
  are no instance. Only with pages does `2⁻¹²⁰` stay the largest.
* *Refused strings.* The distance `δ` is paid for each answer of `F` that is read, and a step of a batch counts `β` times in the price of key generation. With the spare
  strings of the specification `δ` is `2^-259.5` on the programs of `code/yedoma` in plain profiles, at the largest batch of 64 (counts in
  `code/yedoma/runs/streams.txt`), which caps these reads at `2^122.0` among nine holders with nobody corrupt (`2^-260.5` and `2^123.0` at 32). On the frames of
  `Met`, with each entry read so, it is `2^-253.0`, with a cap of `2^115.5`. No such instance is shown.
* *Work.* No claim counts the cost of a reduction. `Counted` and `Relayed` give the premises of `SeedEngine.Specified.SetCalls`, `FormCalls`, `AboveCalls` and
  `DealtCalls`. A solver runs all parties and oracles under keys itself, and its calls of these oracles are not counted.
* *The draw.* The stock forger of `Unforgeable` and `AtDesign` runs the conditional draw of `rule`. `Statement.Written` and `Further` have the written draw, and one
  conditional draw stays in the step to the stock signer.
* *The corrupt set.* The data fit one corrupt set, and `Statement.Deployed` has the form for one deployment.

**Further departures from `proofs/yedoma.md`.** There is one set-up, and the dealer lies outside the theorem there. The reduction reads and sets calls of `H'`. The guess
of a seed, streams that run out, fresh bytes that are guessed and equal keys of pages have terms of their own. No form takes `F` as an oracle. -/
noncomputable section
namespace ExactSeeds.Joined.Specified
open Classical Finset Function Common Common.Regularity Suite
open Shares (Engine)
open SeedEngine.Setting (Has Few)
open SeedEngine.Specified (Hashing Streaming Sizes Suffices Form Dealing Top price layerCost setTerms dealtSimulator dealtTerms
  dealtCost)
open SeedEngine.Setup.Setting (Serves Look Wire Hedging Derive reorder unhedged freshOpens freshSimulator wiredBound idealWith)
open scoped BigOperators

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}

/-! ## Premises -/

/-- Programs read values within `δ` of uniform, also beside what time shows, all programs read and show alike unless `apart` is 1, at most a share `η` of the
streams of `H'` runs out, and a label has at most
`most` keys of pages. -/
def Reads {E : SeedEngine.Setting} [E.Chosen] {Y : Hashing E} (K : Streaming Y) (X : E.Profile) (z : Sizes) : Prop :=
  K.long.Reads X z.δ z.apart ∧ K.Timed X z.δ z.apart ∧ Suffices X z.η ∧ ∀ l, (K.reach l).keys ≤ z.most
variable (Z) in
/-- The premises of `Joined.Statement.WholeClaims`, with those of the engine as specified on streams. -/
structure Paging.Fits (expandA : Rho → Mat) (C : Finset G.H) (z : Sizes) : Prop where
  keys : S.Fits expandA C z.k ∧ Reads Z.top S.X z ∧ z.link = 1
  batches : ∀ A, (S.J A).Fits A C z.k ∧ Reads (Z.low A) (S.J A).X z
  runs : G.Fits C z.k ∧ ∀ A u, statDist ((unif _).map (Z.read A u)) (unif u.Ans) ≤ z.δ
  covers : ∀ A B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family

/-! ## Counts -/

/-- The asks under keys that `o` marks. -/
def Act.asks (o : {A : Mat} → (S.J A).Ask → Bool) : Act Z P B → Bool
  | .under _ (.ask x) => o x
  | _ => false
/-- The input of a start of key generation that the party takes. -/
def Act.taken : (c : Act Z P B) → c.Ans RB → Option S.E.Name
  | .start _ x, .named .. => some x
  | _, _ => none
/-- The key and the input of a start of a batch that the party takes. -/
def Act.takenUnder : (c : Act Z P B) → c.Ans RB → Option ((kid : S.Kid) × kid.J.E.Name)
  | .under kid (.ask (.start _ x)), some (.named ..) => some ⟨kid, x⟩
  | _, _ => none
/-- The counts `m` for key generation and `n` under all keys together, as in `Suite.Keeps`, where calls of `H'` are in raw form. The forger asks for
time at most `t` times. -/
structure Keeps (A : Attacker Z P RB) (m : SeedEngine.Setting.Counts) (n : Counts) (t : ℕ) : Prop where
  keyHashes : A.Calls (fun | .hash _ => true | _ => false) m.hashes
  keySteps : A.Calls (fun | .start .. | .join .. | .round .. => true | _ => false) m.steps
  keySalts : A.Calls (fun | .draw .. => true | _ => false) m.salts
  keyTests : A.Calls (fun | .join .. | .verdict .. => true | _ => false) m.tests
  keyNames : Few Act.taken m.names A ∅
  batchHashes : A.Calls (fun | .under _ (.hash _) => true | _ => false) n.batch.hashes
  batchSteps : A.Calls (Act.asks fun | .start .. | .join .. | .round .. => true | _ => false) n.batch.steps
  salts : A.Calls (fun | .under _ (.draw ..) => true | _ => false) n.batch.salts
  batchTests : A.Calls (Act.asks fun | .join .. | .verdict .. => true | _ => false) n.batch.tests
  names : Few Act.takenUnder n.batch.names A ∅
  hashes : A.Calls (fun | .under _ (.oracle _) => true | _ => false) n.hashes
  steps : A.Calls (Act.asks fun | .run .. | .reply .. => true | _ => false) n.steps
  tests : A.Calls (Act.asks fun | .reply _ _ _ (some _) => true | _ => false) n.tests
  approvals : A.Calls (Act.asks fun | .approved .. => true | _ => false) n.approvals
  clocks : A.Calls (fun | .clock .. | .under _ (.clock ..) => true | _ => false) t
/-- The counts with no call of the hash in typed form. -/
def raw (m : SeedEngine.Setting.Counts) : SeedEngine.Setting.Counts := { m with hashes := 0 }
/-- The counts behind a layer: a typed call for each raw one, and one more for each step. -/
def typed (m : SeedEngine.Setting.Counts) : SeedEngine.Setting.Counts := { m with hashes := m.hashes + m.steps }
/-- The counts of the forger for one key. -/
def more (n : Counts) : Counts := { n with batch := typed n.batch }
variable (G) in
/-- The calls that read in key generation, the `t` calls for time and all answers of `F` under keys, if `β` bounds those of one step of a batch. -/
def allReads (m : SeedEngine.Setting.Counts) (n : Counts) (t β : ℕ) : ℕ := m.steps + m.tests + t + n.streams G β

/-! ## Prices -/

variable (Z) in
/-- The price under one key. It sums the terms of `SeedEngine.Specified.ToPlain`, a term for keys of pages of known streams of runs that meet keys
of first coins, and the price of reading values in runs. -/
def reading (A : Mat) (z : Sizes) (n : Counts) (t : ℕ) : ℝ :=
  let J := S.J A
  let reads := n.streams G 1 + t
  layerCost (Z.Y A) z (raw n.batch) n.batch.hashes reads + J.E.readCost (typed n.batch) reads z.δ z.apart +
    n.batch.salts * (n.batch.hashes + n.batch.salts) / Fintype.card (Z.Y A).Fresh +
    (((Z.Y A).first.keys + z.most * (2 ^ 16 * Fintype.card J.E.Sets)) * (n.batch.hashes + n.batch.steps) : ℕ) ^ 2 / Fintype.card J.E.Dg +
    2 * (G.most + 4 * Γ.N ^ 3) * (n.steps + n.approvals) * z.δ

section Ends
variable (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn)
/-- The terms for `F` under hidden seeds and keys for covers. -/
def seedTerms (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB) (A : Attacker Z P RB) : ℝ :=
  setTerms T S.X (filling Z.fill₀) F opens V {S.E.plus} (whole H C cap strong A)
/-- **One bound for each set-up.** The game from the KEM has `q` calls of the hash for pair keys and `q'` of those for salts and coins. The game from a dealer has
`d` deals and `q` calls of its hashes. For each forger that meets `ok`, the chance is at most the terms of its set-up, the terms for `F` under seeds
and `rest`. -/
def Bounded (ok : {B : Type} → {RB : B → Type} → Attacker Z P RB → Prop)
    (rest : {B : Type} → {RB : B → Type} → (B → Option (P.Id × P.H × P.Terms)) → P.Simulator B RB → Attacker Z P RB → ℝ) : Prop :=
  (∀ (W : P.Wiring) (D : Hedging W) (A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D))) (q q' : ℕ), ok A →
    A.Calls (fun | .setup (.inl (.inl (.hash _))) => true | _ => false) q → A.Calls (fun | .setup (.inl (.inr _)) => true | _ => false) q' →
    onKem H C cap strong T F D A ≤ wiredBound (unhedged D ((keyed H C cap strong T F A).via (reorder D))) q +
      (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh +
      |seedTerms H C cap strong T F (freshOpens D) (freshSimulator D) A| + rest (freshOpens D) (freshSimulator D) A) ∧
  ∀ (D : Dealing P) (A : Attacker Z P (Dealing.Post.Ans (D := D))) (d q : ℕ), ok A →
    A.Calls (fun | .setup (.inl c) => c.deals | _ => false) d → A.Calls (fun | .setup (.inl c) => c.hashes | _ => false) q →
    onDealer H C cap strong T F D A ≤ dealtTerms D (keyed H C cap strong T F A) d + dealtCost D d q +
      |seedTerms H C cap strong T F Dealing.Post.opens (dealtSimulator D) A| + rest Dealing.Post.opens (dealtSimulator D) A
end Ends

/-! ## The claims -/

/-- **The counts.** As an environment of set-up and engine, the forger with the parties keeps to the counts that the claims of
`SeedEngine.Specified` ask for, and each read names a key that the reader has. The forger for one key keeps to `more n`. -/
def Counted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (B : Type) (RB : B → Type) (C : Finset G.H) (A : Attacker Z P RB) (m : SeedEngine.Setting.Counts) (n : Counts) (t : ℕ), Keeps A m n t →
  (∀ cap strong β, (∀ M, (S.J M).stepReads ≤ β) →
    SeedEngine.Specified.Counted (whole H C cap strong A) (raw m) m.hashes (allReads G m n t β)) ∧
  (∀ cap strong expandA z, Z.Fits expandA C z →
    (whole H C cap strong A).Calls (fun | .inr (.stream j a _) => ¬ Has j a | _ => false) 0) ∧
  ∀ T F opens (V : P.Simulator B RB) r pk, Setup.Keeps (toOne T F opens V H C r A pk) (more n)
/-- **Calls of the set-up.** The parties make no call of the set-up beside those of the forger. -/
def Relayed : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (B : Type) (RB : B → Type) (C : Finset G.H) (A : Attacker Z P RB) (o : B ⊕ P.Look → Bool) (q cap : ℕ) (strong : Bool),
  A.Calls (fun | .setup c => o c | _ => false) q → (whole H C cap strong A).Calls (Sum.elim o fun _ => false) q
/-- **From the ideal step of the set-up to one ideal key,** under any simulator for the set-up. Honest parties take at most `r + 1`
inputs for key generation, `η` bounds the price under one key, `β` the reads in one step of a batch, and `t` the calls for time. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (B : Type) (RB : B → Type)
    (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB) (C : Finset G.H) (cap r t β : ℕ) (z : Sizes) (η : ℝ)
    (strong : Bool) (A : Attacker Z P RB) (m : SeedEngine.Setting.Counts) (n : Counts), Z.Fits expandA C z → Keeps A m n t →
    m.names ≤ r + 1 → (∀ M, (S.J M).stepReads ≤ β) → (∀ M, reading Z M z n t ≤ η) →
  (idealWith opens V).Pr (keyed H C cap strong T F A) ≤ |seedTerms H C cap strong T F opens V A| +
    price Z.Y₀ S.X z (raw m) m.hashes (allReads G m n t β) + (r + 1) *
      ((World.plain H expandA).Pr (game S.J H expandA C cap strong (toOne T F opens V H C r A)) +
        (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η)
/-- **The form of Theorem 10 on the engine as specified, for one set-up.** A forger that corrupts at most `f` holders and the coordinator, while honest
parties take at most `r + 1` inputs for key generation and at most `Q` attempts go on under the winning key, gives a forger of the stock signer
with `L + 1` passes and all of `t` given, which asks for at most `Q` signatures. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Z : Paging S) (P : SeedEngine.Setup.Setting) (T : Serves S.E Z.top.short P)
    (F : P.Dg → Z.top.short.Fn) (C : Finset G.H) (Q L r t β : ℕ) (z : Sizes) (η ε : ℝ) (strong : Bool)
    (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → Z.Fits expandA C z → m.names ≤ r + 1 → (∀ M, (S.J M).stepReads ≤ β) →
    (∀ M, reading Z M z n t ≤ η) → (∀ M, (S.J M).term (more n) z.k ≤ ε) → Γ.σ.delta < 1 →
  let W : World := .plain H expandA
  let U := Γ.setting
  let stock {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) :=
    Online.toStock W U L (toOnline S.J h W C Q (toOne T F opens V H C r A))
  Bounded H C Q strong T F (Keeps · m n t) (fun opens V A => price Z.Y₀ S.X z (raw m) m.hashes (allReads G m n t β) + (r + 1) *
    ((n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound (more n).runs z.k + U.theta ^ Q *
      ((if strong then W.suf65 true (L + 1) (stock opens V A) else W.euf65 true (L + 1) (stock opens V A)) +
        (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U L else U.term) (expandA rho))) + Q / 2 ^ 299))) ∧
  ∀ (B : Type) (RB : B → Type) opens (V : P.Simulator B RB) A pk, (stock opens V A pk).Calls Sum.isRight Q
/-- **Long streams from a cipher.** Let the forger ask for at most `s₀` starts of key generation and `s₁` starts of batches, with at most `size` attempts in
a batch. Then the terms for `F` under seeds split into terms for `F₀` and for the cipher, up to the squares of the blocks for each part of one label of a seed for
each start and each attempt. -/
def Long : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (T : Serves S.E Z.top.short P) (L : Form Z.top P) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
    (V : P.Simulator B RB) (C : Finset G.H) (cap s₀ s₁ size : ℕ) (strong : Bool) (A : Attacker Z P RB),
    A.Calls (fun | .start .. => true | _ => false) s₀ → A.Calls (Act.asks fun | .start .. => true | _ => false) s₁ →
    (∀ M x y, (S.J M).order x = some y → y.r.attempts.length ≤ size) →
  let labels := s₀ + (1 + size) * s₁
  |seedTerms H C cap strong T L.fn opens V A - L.terms T S.X (filling Z.fill₀) opens V {S.E.plus} (whole H C cap strong A) labels| ≤
    L.squares {S.E.plus} labels

/-- The sizes of `SeedEngine.Specified.PriceAtSize` for one engine, with `reads` calls that read. The header says how the price of refused
strings caps them. -/
def AtSpec {E : SeedEngine.Setting} [E.Chosen] (Y : Hashing E) (X : E.Profile) (z : Sizes) (l : ℕ) (m : SeedEngine.Setting.Counts)
    (reads : ℕ) : Prop :=
  E.Paired l ∧ E.Rings l X.used ∧ (typed m).Capped X ∧ reads ≤ 2 ^ 128 ∧ E.perStep * reads * z.δ ≤ 1 / 2 ^ 129 ∧
    Fintype.card Y.Fresh = 2 ^ 512 ∧ Y.first.keys ≤ 2 ∧ Fintype.card E.Sets ≤ 2 ^ 31
variable (Z) in
/-- The sizes of the design and of the specification, for key generation, batches and runs. -/
structure Paging.Sized (z : Sizes) (l l' : ℕ) (m : SeedEngine.Setting.Counts) (n : Counts) (t β : ℕ) : Prop where
  numbers : z.k = q ^ 11 ∧ z.apart ≤ 1 ∧ z.most ≤ 3 ∧ z.η ≤ 1 / 2 ^ 260
  keys : AtSpec Z.Y₀ S.X z l m (allReads G m n t β) ∧ ∀ M, (S.J M).stepReads ≤ β
  batches : ∀ M, AtSpec (Z.Y M) (S.J M).X z l' n.batch (n.streams G 1 + t)
  runs : Joined.Sized S.J l' (more n) ∧ 2 * (G.most + 4 * Γ.N ^ 3) * (n.steps + n.approvals) * z.δ ≤ 1 / 2 ^ 129
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **The figure at the design,** down to FIPS 204 as written. Beside the terms for the set-up and for `F`, key generation costs
`2⁻¹²⁰ + 2⁻¹²⁸` once. The factor `r + 1` multiplies `2⁻¹²⁰ + 2⁻¹²⁶` and the bracket of `Joined.AtDesign`. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound) (Z : Paging S)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (C : Finset G.H) (strong : Bool)
    (Q l l' r t β : ℕ) (z : Sizes) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    P.Ok → Z.Fits (matrixOf X.G .least) C z → Z.Sized z l l' m n t β → m.names ≤ r + 1 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  let W := plain X .least
  let U := Γ.setting
  let real {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) : Fixed.Forger :=
    toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (Online.toStock W U 813 (toOnline S.J h W C Q (toOne T F opens V X.out C r A))))
  let hard (D : Fixed.Forger) : ℝ :=
    Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U 813 else U.term) (matrixOf X.G .least rho))
  Bounded X.out C Q strong T F (Keeps · m n t) (fun opens V A => 1 / 2 ^ 120 + 1 / 2 ^ 128 +
    (r + 1) * (1 / 2 ^ 120 + 1 / 2 ^ 126 + 1.07 * (hard (real opens V A) + premises + 1 / 2 ^ 123))) ∧
  ∀ (B : Type) (RB : B → Type) opens (V : P.Simulator B RB) A, Keeps A m n t → ∀ pk, (real opens V A pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.Joined.Specified
