import Refine.Rime87.Statement.Game
import Rime.Mldsa87.Statement.Numbers
import Rime.Mldsa87.Statement.IdentityClaims
import Rime.Mldsa87.Proof.FewerAttempts.Spec
import Rime.Statement.LiftTrees
/-! # The bounds on forgery, for the code

The right sides are those of Rime/Mldsa87/Statement (Numbers, Claims, IdentityClaims), for the adversary behind the front and twice its messages. Limits:
* SHAKE256 and SHAKE128 are random oracles. The premise asks that the outside calls compute the game's tables, which no
  single instance does, that with the bodies of hash.rs included. So the bounds do not speak of the code with Keccak in
  these two places. F and the identity keys' ML-DSA-87 keep their bodies (Statement/Bodies), apart from the tables.
* The hashes of identity keys stay apart from the tables. This asks more here, since one verifier serves both kinds of key,
  and no term pays for a group key that equals an identity key.
* No claim gives a suite a NIST level. The unit is 2^-256 as at ML-DSA-65, so the bounds pass 1 by about 2^248 classical calls
  of the hashes, and near d q = 2^247 for quantum calls (computed). Suite 4 above five parties has no claim.
* The model's route to solvers in the usual model of quantum queries (End.faces) starts from cut streams and reaches the lattice terms alone. On whole streams,
  and so under adaptive corruption, the quantum terms name their programs alone.
* Keys of suite 6 have the format of ML-DSA-87 and less security: their term MLWE is an instance of its own, on which all rows
  above five parties rest, and at T = N the lattice terms have a divisor that is only shown to be above 0.
* A win asks that the run kept the counts k, which no code keeps. So a host must cap them, and above all the runs of key
  generation: with no such cap, one term passes 1 at 2^64 runs and 2^128 calls of the hashes.
* The game takes place only if each honest seed gives an identity key. No claim bounds the chance that a seed gives none.
* The hedged bounds take Rarely δ, a worst case over each seed, context and message, which no claim shows at ML-DSA-87. The
  other bounds stand in the game where the forger names rnd, which asks more than EUF-CMA.
* In suite 4 an attempt counts as released when its accept bit is sent, as in Rime/Mldsa87/Model/FlagsGame.lean.
* Under wanted attempts the adversary is not shown the picks. The calls by which it computes them count as its own.
* The number of attempts is fixed before the game, as T and N are. A later choice would cost a sum over its K - T values.
* The hosts run neither Signer::hedged nor unless_stuck, which the crate asks of its callers. Calls has their clauses.
* The counts bound calls and messages, and no running time. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
open Common Finset Numbers Model.Closed
open Model.Identity (Rarely)
/-- The model's premises on a set U, a party i and counts k. -/
def Premises (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (U : PieceSet (G φ κ)) (i : Fin ρ.n) (k : Model.Counts) : Prop :=
  Bound.Fit U i ∧ k.Under (φ.world87 κ)
/-- P holds in each game on the code: at functions, a row, outside calls that compute the tables, the model's premises on a
set U, a party i and counts k, and a win that the mode serves. -/
def EachGame (P : ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n), (Tables φ κ → rime.Ext) → PieceSet (G φ κ) → Fin ρ.n → Model.Counts → Bool → Prop) :
    Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) code, (∀ g, Computes (X := code g) φ g.oracles) → ∀ U i k,
  Premises φ κ U i k → ∀ weak, (Form.mode = .wanted → weak = true) → P φ κ code U i k weak
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
/-- The chance of a forgery against the code. If fewest holds, some honest party made at most Q_g runs, and else the party h. -/
def forges (code : Tables φ κ → rime.Ext) (k : Model.Counts) (fewest : Prop) (weak : Bool)
    (A : Player φ κ (Model.Output ρ (φ.world87 κ))) : ℝ := chance code k fewest weak fun vk => (·, 0) <$> A vk
/-- The two bounds with numbers, where id gives the terms for the identity keys. -/
def Under (code : Tables φ κ → rime.Ext) (U : PieceSet (G φ κ)) (i : Fin ρ.n) (k : Model.Counts) (weak : Bool)
    (A : Player φ κ (Model.Output ρ (φ.world87 κ))) (ε : ℝ) (id : ∀ h, Inner ρ (Model.counting (φ.world87 κ) h) → ℝ)
    (id' : Inner ρ (φ.world87 κ) → ℝ) : Prop :=
  forges code k True weak A ≤ ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world87 κ) h) weak U i
    (inner (w := wire φ κ) h (toModel A)) ε (id h (inner (w := wire φ κ) h (toModel A))) ∧
  forges code k False weak A ≤ partyTerms weak U i (direct (w := wire φ κ) (toModel A)) ε (id' (direct (w := wire φ κ) (toModel A)))
/-- Hedged and NamedRnd hold for an adversary of the code with qH calls of the hashes and qM messages (under wanted
attempts for the weak win alone). -/
def Bounded : Prop := EachGame fun φ ρ κ code U i k weak => Model.Closed.Capped (φ.world87 κ) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := eps (Model.Closed.size ρ (φ.world87 κ) Shown.whole qH (2 * qM))
    (∀ δ d, Rarely (φ.world87 κ).identity δ → Under code U i k weak A ε (fun h B => identityTerms (W := Model.counting (φ.world87 κ) h) δ d B ε (2 * qM))
      fun B => identityTerms δ d B ε (2 * qM)) ∧
    Under code U i k weak A ε (fun h => namedRndTerms (W := Model.counting (φ.world87 κ) h)) namedRndTerms

/-- A quantum adversary calls both hashes in superposition and sends classical messages. As in the model, its chance is
that of its shadow (Quantum/Statement/Model.lean). -/
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world87 κ)) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Model.Output ρ (φ.world87 κ))
/-- The adversary of the model with the registers and first vector of F, whose tree is that of F under the front. -/
def Foe.lifted (F : Foe φ κ) : Model.QuantumAdversary (face φ κ) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) Front.start⟩
/-- The front keeps every bound on gains. The game answers a call of a hash from one cell of the tables and keeps its state.
The lifted adversary is the adversary behind the front, with the same counts, and stays in the usual model if F does. The
front is pointwise on calls of the hashes. Numbers.Solvers and End.faces give the cost of the reductions around it. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α) (v : Gains), v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  (∀ vk, Law.Pointwise Sum.isLeft Sum.isLeft 1 (front (φ := φ) (κ := κ) vk)) ∧ ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h
/-- The hedged bounds Counted and Quantum hold for the code, at all counts up to 2^256 runs (under wanted attempts for the weak win alone). -/
def Exact : Prop := EachGame fun φ _ κ code U i k weak => ∀ δ s, Rarely (φ.world87 κ).identity δ → ∀ y : Bound.Choice, y.Ok → ∀ qM,
  (∀ A qH, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    forges code k True weak A ≤ Model.Identity.onFewest (w := wire φ κ) δ s U i y weak (toModel A) (.counted qH) (2 * qM)) ∧
  ∀ (F : Foe φ κ) q d h, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow qM →
    forges code k True weak F.shadow ≤ Model.Identity.onFewest (w := wire φ κ) δ s U i y weak F.lifted.shadow (looks q d h) (2 * qM)
/-- The same with no premise on giving up, where identity keys enter by the game in which the forger names rnd: at gains that
bound the adversary, at the gains of qH classical calls, and against quantum adversaries. -/
def ExactNamedRnd : Prop := EachGame fun φ _ κ code U i k weak => ∀ y : Bound.Choice, y.Ok → ∀ qM A (v : Gains), Sends Sum.isLeft A qM →
  (Rime.Mldsa87.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ (∃ qH, v = .counted qH ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) qH) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) →
  forges code k True weak A ≤ Model.onFewest (w := wire φ κ) U i y weak (toModel A) v (2 * qM)
omit [Form] [Shown] in
/-- Under fewer attempts the wire is the model's option on the wire of the mode, whose bit 32 is clear. -/
def Optioned : Prop := ∀ (m : Mode) (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  @wire { mode := m, fewer := true } φ ρ κ = Fewer.option (@wire { mode := m } φ ρ κ) ∧ (@suite { mode := m } ρ).val / 32 % 2 = 0
end Rime.Mldsa87.MaskedForm.Tie
