import Refine.Rime.Statement.Bodies
import Refine.Rime.Statement.Bound
import Refine.Rime.Statement.Gated.Game
import Rime.BoundSessions.Statement
/-! # Bound sessions: the bounds on forgery, for the code

The right sides are those of Rime/BoundSessions/Statement.lean and, in ExactNamedRnd, of Statement/Claims.lean there, for the
adversary behind the front and twice its messages. Counted (Statement/Calls) and Optioned (Statement/Bound) stand in the plain claim alone.
The limits of Statement/Bound hold here too. The bounds say that the option keeps unforgeability under static corruption.
They do not say that it protects a signer whose state is copied or whose fresh bytes repeat, since the game has neither, and
the model's claim on agreement is not carried to the code. No clause of the game reads what tags, gates or locks add,
and single use of states rests on the host. The equal chances of Carries, and GivesUp δ with δ below 1 at ML-DSA-87, ask that
every seed gives a key (for δ, one that is not blank), which no claim shows. The forms with named rnd ask no such premise. The model counts no calls of F for
this option. As in the plain claim, no single instance of the outside calls computes all tables, and Bodies stands apart. -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
open Common Finset
def EachGame (P : ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n), (Tables φ κ → rime.Ext) → PieceSet (G φ κ) → Fin ρ.n → Model.Counts → Bool → Prop) :
    Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) code, (∀ g, Computes (X := code g) φ g.oracles) → ∀ U i k,
  Premises (W := φ.world κ) U i (wire φ κ) k → ∀ weak, P φ κ code U i k weak
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
def forges (code : Tables φ κ → rime.Ext) (k : Model.Counts) (fewest : Prop) (weak : Bool)
    (A : Player φ κ (Model.Output ρ (φ.world κ))) : ℝ := chance code k fewest weak fun vk => (·, 0) <$> A vk
/-- Numbers holds for an adversary of the code with qH calls of the hashes and qM messages. -/
def Bounded : Prop := EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) → ∀ δ d, GivesUp (φ.world κ) δ →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH (2 * qM)
    forges code k True weak A ≤ ∑ h ∈ univ \ κ.C, BoundSessions.partyTerms (W := Model.counting (φ.world κ) h) weak U i
      (BoundSessions.inner (w := wire φ κ) h (toModel A)) ε
      (BoundSessions.identityTerms (W := Model.counting (φ.world κ) h) δ d (BoundSessions.inner (w := wire φ κ) h (toModel A)) ε (2 * qM)) ∧
    forges code k False weak A ≤ BoundSessions.partyTerms weak U i (BoundSessions.direct (w := wire φ κ) (toModel A)) ε
      (BoundSessions.identityTerms δ d (BoundSessions.direct (w := wire φ κ) (toModel A)) ε (2 * qM))
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world κ)) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Model.Output ρ (φ.world κ))
def Foe.lifted (F : Foe φ κ) : BoundSessions.Model.QuantumAdversary (face φ κ) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) Front.start⟩
/-- Lifts of Statement/Bound, for this front, with the messages on all branches. The first case of the front shows that it is pointwise on calls of the hashes,
which no clause states. BoundSessions.Solvers and LateTie give the cost of
the reductions around the lifted adversary. The layers below carry no count on all branches, so the classical calls that follow
messages are counted on the branches that can happen. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α) (v : Gains), v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    (∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h) ∧
    ∀ N, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft (fun i => (F.tree i).skel) N → Sends Sum.isLeft (fun i => (F.lifted.tree i).skel) (2 * N)
/-- ClassicalBound and QuantumBound hold for the code, at all counts up to 2^256 runs. -/
def Exact : Prop := EachGame fun φ _ κ code U i k weak => ∀ δ s, GivesUp (φ.world κ) δ → ∀ y : Bound.Choice, y.Ok → ∀ qM,
  (∀ A qH, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    forges code k True weak A ≤ BoundSessions.exactBound (w := wire φ κ) δ s U i y weak (toModel A) (.counted qH) (2 * qM)) ∧
  ∀ (F : Foe φ κ) q d h, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow qM →
    forges code k True weak F.shadow ≤ BoundSessions.exactBound (w := wire φ κ) δ s U i y weak F.lifted.shadow (.quantum q d h) (2 * qM)
/-- Bounded and Exact with no premise on giving up, where identity keys enter by the game in which the forger names rnd. -/
def BoundedNamedRnd : Prop := EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH (2 * qM)
    forges code k True weak A ≤ ∑ h ∈ univ \ κ.C, BoundSessions.partyTerms (W := Model.counting (φ.world κ) h) weak U i
      (BoundSessions.inner (w := wire φ κ) h (toModel A)) ε
      (BoundSessions.namedRndTerms (W := Model.counting (φ.world κ) h) (BoundSessions.inner (w := wire φ κ) h (toModel A))) ∧
    forges code k False weak A ≤ BoundSessions.partyTerms weak U i (BoundSessions.direct (w := wire φ κ) (toModel A)) ε
      (BoundSessions.namedRndTerms (BoundSessions.direct (w := wire φ κ) (toModel A)))
def ExactNamedRnd : Prop := EachGame fun φ _ κ code U i k weak => ∀ y : Bound.Choice, y.Ok → ∀ qM A (v : Gains), Sends Sum.isLeft A qM →
  (Rime.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ (∃ qH, v = .counted qH ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) qH) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ), v = .quantum q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) →
  forges code k True weak A ≤ BoundSessions.Model.onFewest (w := wire φ κ) U i y weak (toModel A) v (2 * qM)
def Claim : Prop := Refines ∧ Same ∧ Carries ∧ Unique ∧ Bounded ∧ Lifts ∧ Exact ∧ BoundedNamedRnd ∧ ExactNamedRnd ∧ Follows ∧ Clears ∧ Hashes
omit [Form] in
/-- The claims for each mode that the model of this option has. -/
def Claims : Prop := (∀ [Form], Form.bound = true → Form.mode ≠ .wanted → Claim ∧ Tie.Unique ∧ Judged ∧ Assembles) ∧ Bodies
end Rime.Tie.Gated
