import Refine.Rime.Statement.Game
import Rime.Statement
import Rime.Proof.FewerAttempts.Spec
import Rime.Statement.LiftTrees
/-! # The bounds on forgery, for the code

The right sides are those of Rime/Statement.lean, for the adversary behind the front and twice its messages. Limits:
* SHAKE256 and SHAKE128 are random oracles. The premise asks that the outside calls compute the game's tables, which no
  single instance does, that with the bodies of hash.rs included. So the bounds do not speak of the code with Keccak in
  these two places. F and ML-DSA-87 keep their bodies (Statement/Bodies), apart from the tables.
* A call of a hash shows the bytes of the model's answer at that input, and no more. At pads, boxes, root keys, tr, μ and the commitment hash these are more than the specification reads.
* A win asks that the run kept the counts k, which no code keeps. So a host must cap them, and above all the runs of key
  generation: with no such cap, one term passes 1 at 2^64 runs and 2^128 calls of the hashes.
* The game takes place only if each honest seed gives an identity key. No claim bounds the chance that a seed gives none.
* The hedged bounds, whose terms for identity keys are EUF-CMA under a signer that draws rnd, take GivesUp δ. At ML-DSA-87 a δ below 1 asks that every seed
  gives a key that is not blank, which no claim shows.
* The bounds with named rnd ask more of the identity keys than EUF-CMA, since the forger names the signer's randomness.
* In suite 2 an attempt counts as released when its accept bit is sent, as in Rime/Model/FlagsGame.lean.
* Under wanted attempts the adversary is not shown the picks. The calls by which it computes them count as its own.
* The number of attempts is fixed before the game, as T and N are. A later choice would cost a sum over its K - T values.
* The hosts of these games run neither Signer::hedged nor unless_stuck, which the crate asks of its callers. Statement/Calls has their clauses. With no bound
  sessions, Statement/Hedged has the classical bounds with numbers for a host that calls Signer::hedged.
* The counts bound calls and messages, and no running time. The hosts pass the signer's own key name with each approval, so the bounds do not use the refusal of
  another name, which Statement/Calls states. With no bound sessions, Statement/Named has the hedged bounds with numbers for an adversary that names the key of
  each approval. -/
noncomputable section
namespace Rime.Tie
variable [Form]
open Common Finset
/-- P holds in each game on the code: at functions, a row, outside calls that compute the tables, the model's premises on a
set U, a party i and counts k, and a win that the mode serves. -/
def EachGame (P : ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n), (Tables φ κ → rime.Ext) → PieceSet (G φ κ) → Fin ρ.n → Model.Counts → Bool → Prop) :
    Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) code, (∀ g, Computes (X := code g) φ g.oracles) → ∀ U i k,
  Premises (W := φ.world κ) U i (wire φ κ) k → ∀ weak, (Form.mode = .wanted → weak = true) → P φ κ code U i k weak
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
/-- The chance of a forgery against the code. If fewest holds, some honest party made at most Q_g runs, and else the party h. -/
def forges (code : Tables φ κ → rime.Ext) (k : Model.Counts) (fewest : Prop) (weak : Bool)
    (A : Player φ κ (Model.Output ρ (φ.world κ))) : ℝ := chance code k fewest weak fun vk => (·, 0) <$> A vk
/-- The two bounds with numbers, where id gives the terms for the identity keys. -/
def Under (code : Tables φ κ → rime.Ext) (U : PieceSet (G φ κ)) (i : Fin ρ.n) (k : Model.Counts) (weak : Bool)
    (A : Player φ κ (Model.Output ρ (φ.world κ))) (ε : ℝ) (id : ∀ h, Inner ρ (Model.counting (φ.world κ) h) → ℝ)
    (id' : Inner ρ (φ.world κ) → ℝ) : Prop :=
  forges code k True weak A ≤ ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world κ) h) weak U i
    (inner (w := wire φ κ) h (toModel A)) ε (id h (inner (w := wire φ κ) h (toModel A))) ∧
  forges code k False weak A ≤ partyTerms weak U i (direct (w := wire φ κ) (toModel A)) ε (id' (direct (w := wire φ κ) (toModel A)))
/-- Numbers and NumbersNamedRnd hold for an adversary of the code with qH calls of the hashes and qM messages (under wanted
attempts for the weak win alone). -/
def Bounded : Prop := EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH (2 * qM)
    (∀ δ d, GivesUp (φ.world κ) δ → Under code U i k weak A ε (fun h B => identityTerms (W := Model.counting (φ.world κ) h) δ d B ε (2 * qM))
      fun B => identityTerms δ d B ε (2 * qM)) ∧
    Under code U i k weak A ε (fun h => namedRndTerms (W := Model.counting (φ.world κ) h)) namedRndTerms

/-- A quantum adversary calls both hashes in superposition and sends classical messages. As in the model, its chance is
that of its shadow (Quantum/Statement/Model.lean). -/
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world κ)) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Model.Output ρ (φ.world κ))
/-- The adversary of the model with the registers and first vector of F, whose tree is that of F under the front. -/
def Foe.lifted (F : Foe φ κ) : Model.QuantumAdversary (face φ κ) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) Front.start⟩
/-- The front keeps every bound on gains. The game answers a call of a hash from one cell of the tables and keeps its state.
The lifted adversary is the adversary behind the front, with the same counts, and stays in the usual model if F does. The first case of the front shows that it
is pointwise on calls of the hashes, which no clause states. So
Rime.Solvers gives the cost of the reductions around it, where the classical calls that follow messages are counted on the
branches that can happen. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α) (v : Gains), v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h
/-- ClassicalBound and QuantumBound hold for the code, at all counts up to 2^256 runs (under wanted attempts for the weak win alone). -/
def Exact : Prop := EachGame fun φ _ κ code U i k weak => ∀ δ s, GivesUp (φ.world κ) δ → ∀ y : Bound.Choice, y.Ok → ∀ qM,
  (∀ A qH, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    forges code k True weak A ≤ exactBound (w := wire φ κ) δ s U i y weak (toModel A) (.counted qH) (2 * qM)) ∧
  ∀ (F : Foe φ κ) q d h, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow qM →
    forges code k True weak F.shadow ≤ exactBound (w := wire φ κ) δ s U i y weak F.lifted.shadow (.quantum q d h) (2 * qM)
/-- The same with no premise on giving up, where identity keys enter by the game in which the forger names rnd: at gains that
bound the adversary, at the gains of qH classical calls, and against quantum adversaries. -/
def ExactNamedRnd : Prop := EachGame fun φ _ κ code U i k weak => ∀ y : Bound.Choice, y.Ok → ∀ qM A (v : Gains), Sends Sum.isLeft A qM →
  (Rime.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ (∃ qH, v = .counted qH ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) qH) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ), v = .quantum q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) →
  forges code k True weak A ≤ Model.onFewest (w := wire φ κ) U i y weak (toModel A) v (2 * qM)
omit [Form] in
/-- Under fewer attempts the wire is the model's option on the wire of the mode, whose bit 32 is clear. -/
def Optioned : Prop := ∀ (m : Mode) (b : Bool) (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  @wire { mode := m, fewer := true, bound := b } φ ρ κ = Fewer.option (@wire { mode := m, bound := b } φ ρ κ) ∧
    (@suite { mode := m, bound := b } ρ).val / 32 % 2 = 0
end Rime.Tie
