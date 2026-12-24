import Refine.RimeSeeded.Statement.Game
import Rime.Statement.LiftTrees
/-! # The bounds on forgery, for the code

The right sides are those of Rime/Estimates/Statement.lean, for the adversary behind the front and twice its messages. That
file lists what they assume: grid MLWE in suite 7, check (V19), lost seeds that nobody reads, and accept bits that count as
releases whether or not a response follows. Further limits:
* SHAKE256 and SHAKE128 are random oracles. The premise asks that the outside calls compute the game's tables, which no
  single instance does, that with the bodies of hash.rs included. So the bounds do not speak of the code with Keccak there.
* A call of a hash shows the bytes of the model's answer at that input, and no more. At pads, boxes, tr, μ and the commitment hash these are more than the specification reads.
* A win asks that the run kept the counts k, which no code keeps. All but Q_g are sums over the honest parties and devices,
  so each must cap its own calls, refused ones too. Runs need a cap above all: at 2^128 calls of the hashes the
  bound with numbers passes 1 from Q_g = Q_run = 2^58 to 2^63, by the row and the corrupt set (computed).
* The game takes place only if each honest seed gives an identity key. No claim bounds the chance that a seed gives none.
* Bounded and Exact take GivesUp δ. At ML-DSA-87 a δ below 1 asks that every seed gives a key that is not blank, which no claim shows, and at
  δ = 1 they are void. With SHAKE read as random, a seed fails with a chance near 2^-541, gives a blank key with one near 2^-413 if t
  is uniform, and δ is near 2^-250 (estimates).
  The forms with named rnd take no δ. Their right sides are those of Rime/Estimates/Repair/Statement/{Forgery,Numbers}.lean.
  Their game for identity keys asks more than EUF-CMA, since the forger names rnd and a message counts as signed only if a
  signature came back, and they hold the term slip and key-only forgery under a uniform key.
* The crate asks hosts to hedge each Commit and to test for a stuck source. The game's host does neither, and no clause
  carries the bounds to such a host. The hedge hashes the party's seed at an input that the model lacks.
* No clause says that the game on the code reaches each move of the model.
* The log takes the reason of a failed Commit and the accept bits from the code, so the bounds are read with Refines.
* The model's number against quantum adversaries is on typed oracles, and is not carried. The quantum bounds take their
  meaning from Rime.Estimates.Solvers, with its limits.
* No claim says that a repair succeeds or restores the certified seeds. The counts bound no running time. -/
noncomputable section
namespace Rime.Tie.Seeded
open Common Finset
open Rime.Estimates.Repair.Model (Counts counting)
/-- P holds in each game on the code: at functions, a row, outside calls that compute the tables and refuse ML-KEM keys of
other lengths, and the model's premises on a set U of T - 1 parties that holds the corrupt ones, a party i and counts k. -/
def EachGame (P : ∀ (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n), (Tables φ κ → rime.Ext) → PieceSet (G φ κ) → Fin ρ.n → Counts → Prop) :
    Prop := ∀ (φ : Fns), ∀ ρ ∈ Estimates.rows, ∀ (κ : Tie.Caps ρ.n) code, (∀ g, Computes (X := code g) φ g.oracles ∧ @Lengths (code g)) →
  ∀ U i k, Estimates.Premises (W := world φ κ) U i (wire φ κ) k → P φ κ code U i k
/-- The two right sides of Rime.Estimates.Numbers: the sum over the honest parties, and the terms for the party h. -/
def sides {ρ : Estimates.Row} {W : World ρ.n} (w : Encoding.Wire (Estimates.Masked.setting ρ W)) (k : Counts) (c : Win)
    (U : PieceSet (Estimates.Masked.setting ρ W)) (i : Fin ρ.n) (γ δ : ℝ) (d : W.identity.Sig) (B : Estimates.Adversary w) (ε : ℝ) (qM : ℕ) : ℝ × ℝ :=
  (∑ h ∈ univ \ W.C, Estimates.partyTerms (W := counting W h) k c U i γ (Estimates.Repair.Model.inner h B) ε
      (Estimates.identityTerms (W := counting W h) k δ d (Estimates.Repair.Model.inner h B) ε qM),
    Estimates.partyTerms (W := W) k c U i γ (Estimates.own B) ε (Estimates.identityTerms (W := W) k δ d (Estimates.own B) ε qM))
/-- The bounds with numbers hold for an adversary of the code with qH calls of the hashes and qM messages, for the weak, the
released and the strong win. -/
def Bounded : Prop := EachGame fun φ ρ κ code U i k => Estimates.Capped (world φ κ) k → ∀ δ d γ, Estimates.GivesUp (world φ κ) δ →
  Estimates.Repair.Slip.Spread (world φ κ).kem γ → ∀ c A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    let r := sides (wire φ κ) k c U i γ δ d (toModel A) (Estimates.unit ρ qH (2 * qM)) (2 * qM)
    chance code k True c A ≤ r.1 ∧ chance code k False c A ≤ r.2
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n}
/-- A quantum adversary calls both hashes in superposition and sends classical messages. As in the model, its chance is that
of its shadow. -/
abbrev Foe (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) :=
  Quantum.Attacker (Identities φ κ) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Forgery (G φ κ))
/-- The adversary of the model with the registers and first vector of F, whose tree is that of F under the front. -/
def Foe.lifted (F : Foe φ κ) : Estimates.Repair.Model.QuantumAdversary (face φ κ) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) Front.start⟩
/-- The front keeps every bound on gains. The game answers a call of a hash from one cell of the tables and keeps its state.
The front is pointwise on calls of the hashes. The lifted adversary is the adversary behind the front, with the same counts,
and stays in the usual model if F does. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α) (v : Gains), v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code k g s, host code k g (.inl o) s = .pure (m (g z), s)) ∧
  (∀ vk, Law.Pointwise Sum.isLeft Sum.isLeft 1 (front (φ := φ) (κ := κ) vk)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h
/-- The exact bounds hold for the code at all counts up to 2^256 runs, for classical and for quantum adversaries. -/
def Exact : Prop := EachGame fun φ _ κ code U i k => ∀ δ s, Estimates.GivesUp (world φ κ) δ → ∀ y : Estimates.Bound.Choice, y.Ok → ∀ c qM,
  (∀ A qH, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    chance code k True c A ≤ Estimates.exactBound (w := wire φ κ) k δ s U i y c (toModel A) (.counted qH) (2 * qM)) ∧
  ∀ (F : Foe φ κ) q d h, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow qM →
    chance code k True c F.shadow ≤ Estimates.exactBound (w := wire φ κ) k δ s U i y c F.lifted.shadow (.quantum q d h) (2 * qM)
/-- The same with no premise on giving up, where identity keys enter by the game in which the forger names rnd: at gains that
bound the adversary, at the gains of qH classical calls, and against quantum adversaries. -/
def ExactNamedRnd : Prop := EachGame fun φ _ κ code U i k => ∀ y : Estimates.Bound.Choice, y.Ok → ∀ c qM A (v : Gains), Sends Sum.isLeft A qM →
  (Estimates.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ (∃ qH, v = .counted qH ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) qH) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ), v = .quantum q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) → letI := k.caps
  chance code k True c A ≤ Estimates.Repair.Model.onFewest (w := wire φ κ) Estimates.Repair.Wide.tested U i y c (toModel A) v (2 * qM)
open Estimates.Repair.Closed in
/-- The closed form of that game, for numbers a above the advantages of the named reductions. -/
def Closing {ρ : Estimates.Row} {W : World ρ.n} (w : Encoding.Wire (Estimates.Masked.setting ρ W)) (k : Counts) (c : Win)
    (U : PieceSet (Estimates.Masked.setting ρ W)) (i : Fin ρ.n) (B : Estimates.Adversary w) (ε fewest fixed : ℝ) : Prop := letI := k.caps
  (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) U i c (Estimates.Repair.Model.inner h B) ε (a h)) →
    fewest ≤ ∑ h ∈ univ \ W.C, side ρ W c ε (a h)) ∧ ∀ a, Covers U i c (Estimates.own B) ε a → fixed ≤ side ρ W c ε a
/-- The closed form holds for an adversary of the code with qH calls of the hashes and qM messages. -/
def BoundedNamedRnd : Prop := EachGame fun φ ρ κ code U i k => Estimates.Capped (world φ κ) k →
  ∀ c A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    Closing (wire φ κ) k c U i (toModel A) (Estimates.unit ρ qH (2 * qM)) (chance code k True c A) (chance code k False c A)
end Rime.Tie.Seeded
