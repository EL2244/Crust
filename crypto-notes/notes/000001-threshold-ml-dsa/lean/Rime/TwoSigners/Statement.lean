import Rime.BoundSessions.Statement
import Rime.BoundSessions.Model.FlagsGame
import Rime.Model.FlagsGame
/-! # Rime for two signers in one round trip: the statement

Under the schedule of specs/rime-variants.md, section 7, the coordinator runs beside one signer and sends the other, the
remote signer, one message: the Reveal request and the local signer's reply to Reveal. The remote signer runs Reveal,
forms the Sign request from its own reply and the values received, runs Sign, and sends both replies, or nothing if a step
aborts. No step of a signer changes. This file states Proposition V8 of proofs/rime-variants.md for the masked form and
for accept bits first, each with and without bound sessions, at ML-DSA-65.

The game under the schedule is the forgery game with one more move, the joint message. All moves of the game stay, so
the local signer counts as honest or corrupt as the world says, and the adversary may also send single requests. The
claims hold at each row, and the schedule is meant for T = 2. Corruption is static, and both SHAKE functions are random
oracles, as in Rime/Statement.lean.

The reduction unfolded sends each joint message as two requests. It keeps the chance of a win, the hash calls and the
gains. Each bound is read at the unfolded adversary, and Q_m counts its moves: a joint message counts as two, and any
other move as one. An adversary with N moves under the schedule thus has at most 2 N.

How the model reads the schedule.
* The joint message is a value with typed fields, so the cut of the added bytes from the end of the request comes free.
* It names the local signer. Under the schedule this is the other member of the signer set. A free choice only adds power, by an argument outside Lean. A
  process comes from a move recover of the adversary, which names its party i and whose reply shows. So a wrapper knows i and puts the other member of the set
  in the field. If the set lacks i, Reveal refuses and nothing reads the field. Else the two openings stand at the places that the schedule gives them, and
  view, log and output are the same.
* If Reveal passes and Sign refuses, nothing is sent, but the session is bound, excused from the weak win and counted in
  Q_s, as in the proof of Proposition V8 and in section 3 of proofs/rime.md.
* The coordinator's steps 1 and 4 and the tests on T = 2 and on the length of the message are not modelled.
* The game takes as given that the memory of each honest party is closed to the coordinator.

Same carries any bound on the chance of these four games, and the bounds below are written out for the two masked forms. Left
out: the strong win, the win that counts hash calls itself, the number for quantum adversaries, adaptive corruption,
wanted attempts, reasons and names of parties, suites 7 and 11, other descriptions, the identity scheme as code, bounds
from estimates, repair, the open form, the forms with a judge, ML-DSA-87 and shaped nonces. -/
noncomputable section
namespace Rime.TwoSigners
open Classical Finset Function Shared.Games Common

/-! ## The schedule, for a game with oracle calls O and moves M -/
/-- J holds the joint messages. A message j gives the request first. If got reads a value a of type A off the reply, j and a
give the request second, and got' reads a value of type B off its reply. -/
structure Schedule (M : Type) (R : M → Type) where
  (J : Type) (A B : Type) (first : J → M) (got : (j : J) → R (first j) → Option A)
  (second : J → A → M) (got' : (j : J) → (a : A) → R (second j a) → Option B)
section
variable {I O M α σ Z : Type} {Rep : O → Type} {R : M → Type} {V : Z → Type} (P : Schedule M R)
/-- The replies under the schedule: a joint message gets both values, or nothing. -/
abbrev Schedule.Replies (Rep : O → Type) := Two Rep (Two R fun _ : P.J => Option (P.A × P.B))
/-- How the game answers under the schedule, from its answers host to oracle calls and moves. The remote signer runs the
two steps with nothing between them. -/
def Schedule.host (host : (y : O ⊕ M) → σ → Prog Z V (Two Rep R y × σ)) :
    (y : O ⊕ M ⊕ P.J) → σ → Prog Z V (P.Replies Rep y × σ)
  | .inl o, s => host (.inl o) s
  | .inr (.inl m), s => host (.inr m) s
  | .inr (.inr j), s => do
    let r ← host (.inr (P.first j)) s
    (P.got j r.1).elim (pure (none, r.2)) fun a => (fun z => ((P.got' j a z.1).map (a, ·), z.2)) <$> host (.inr (P.second j a)) r.2
/-- The reduction's answer to one call: a joint message goes down as two requests. -/
def Schedule.split : (y : O ⊕ M ⊕ P.J) → Prog (O ⊕ M) (Two Rep R) (P.Replies Rep y)
  | .inl o => call (Sum.inl o)
  | .inr (.inl m) => call (Sum.inr m)
  | .inr (.inr j) => do
    let r ← call (Sum.inr (P.first j))
    (P.got j r).elim (pure none) fun a => (fun z => (P.got' j a z).map (a, ·)) <$> call (Sum.inr (P.second j a))
/-- The adversary of the game that runs an adversary under the schedule once. It draws nothing and keeps no state. -/
def Schedule.unfolded (A : I → Prog (O ⊕ M ⊕ P.J) (P.Replies Rep) α) : I → Prog (O ⊕ M) (Two Rep R) α :=
  fun i => (A i).via P.split
/-- Hash calls and gains do not grow, and moves at most double. The reduction answers an oracle call by the same call. It
makes of a quantum adversary F the one whose tree is F's tree under these answers (Hosted.tree), with F's registers,
first vector, acts and counts. Its shadow is the unfolded shadow, and it writes answers by F's code if F does. The game
answers an oracle call under the schedule as it does without. -/
def Schedule.Keeps (I α : Type) (Rep : O → Type) : Prop :=
  (∀ A : I → Prog (O ⊕ M ⊕ P.J) (P.Replies Rep) α, (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (P.unfolded A)) ∧
    (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (P.unfolded A i) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (P.unfolded A) (2 * N)) ∧
  (let down := fun y (s : Unit) => (·, s) <$> P.split (Rep := Rep) y;
    Law.Pointwise Sum.isLeft Sum.isLeft 1 down ∧
    ∀ (F : Quantum.Attacker I (O ⊕ M ⊕ P.J) (P.Replies Rep) α) q d c, F.Caps Sum.isLeft 1 q d c →
      let F' : Quantum.Attacker I (O ⊕ M) (Two Rep R) α := ⟨F.S, F.start, fun i => Model.Hosted.tree down (fun a _ => pure a) (F.tree i) ()⟩
      F'.shadow = P.unfolded F.shadow ∧ F'.Caps Sum.isLeft 1 q d c ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
        F.Usual Sum.isLeft enc q d c → F'.Usual Sum.isLeft enc' q d c) ∧
  ∀ (σ Z : Type) (V : Z → Type) (host : (y : O ⊕ M) → σ → Prog Z V (Two Rep R y × σ)) o s, P.host host (.inl o) s = host (.inl o) s
end

variable {ρ : Row} {W : World ρ.n}
/-- A joint message: the process m, the fields of its Reveal request, the local signer's number, and the local signer's
reply to Reveal. -/
structure Joint (ρ : Row) (W : World ρ.n) (E : Type) where
  (m : ℕ) (hd : Dig) (S : SignerSet (Model.setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes)
  (near : Fin ρ.n) (reply : E)
/-- The openings of a Sign request: the local signer's at its place, and the remote signer's own elsewhere. -/
def Joint.openings {E : Type} (j : Joint ρ W E) (own other : Seed) : Fin ρ.n → Seed := update (fun _ => own) j.near other

/-! ## The masked form, and accept bits first -/
/-- The masked form: the local signer's reply is its opening sd. -/
def masked (ρ : Row) (W : World ρ.n) : Schedule (Model.Move ρ W) Model.Move.Reply where
  J := Joint ρ W Seed
  A := Seed
  B := Fin ρ.K → Option (Vec 5 Fq)
  first j := .request j.m (.reveal j.hd j.S j.cms j.sum j.ctx j.msg)
  got _ r := r
  second j sd := .request j.m (.sign j.hd (j.openings sd j.reply))
  got' _ _ r := r
/-- Accept bits first: Sign gives the flags, and Respond stays a move of its own. -/
def flags (ρ : Row) (W : World ρ.n) : Schedule (Model.Flags.Move ρ W) Model.Flags.Move.Reply where
  J := Joint ρ W Seed
  A := Seed
  B := Fin ρ.K → Bool
  first j := .request j.m (.reveal j.hd j.S j.cms j.sum j.ctx j.msg)
  got _ r := r
  second j sd := .request j.m (.sign j.hd (j.openings sd j.reply))
  got' _ _ r := r
/-! ## Bound sessions -/
/-- With bound sessions the local reply holds a gated seed and one tag with its gate. The remote signer takes its own gate
off the local seed and the listed gate off its own, and it hands Sign the listed tag. -/
def ungated (j : Joint ρ W (Seed × B 80)) (own : Seed × (Fin ρ.n → B 80)) : (Fin ρ.n → Seed) × (Fin ρ.n → Key) :=
  (j.openings (xor own.1 (j.reply.2.drop 32 48)) (xor j.reply.1 ((own.2 j.near).drop 32 48)), fun _ => j.reply.2.take 32)
/-- Bound sessions, two rounds. -/
def bound (ρ : Row) (W : World ρ.n) : Schedule (BoundSessions.Model.Move ρ W) BoundSessions.Model.Move.Reply where
  J := Joint ρ W (Seed × B 80)
  A := Seed × (Fin ρ.n → B 80)
  B := Fin ρ.K → Option (Vec 5 Fq)
  first j := .request j.m (.reveal j.hd j.S j.cms j.sum j.ctx j.msg)
  got _ r := r
  second j a := .request j.m (.sign j.hd (ungated j a).1 (ungated j a).2)
  got' _ _ r := r
/-- Bound sessions with accept bits first. -/
def boundFlags (ρ : Row) (W : World ρ.n) : Schedule (BoundSessions.Model.Flags.Move ρ W) BoundSessions.Model.Flags.Move.Reply where
  J := Joint ρ W (Seed × B 80)
  A := Seed × (Fin ρ.n → B 80)
  B := Fin ρ.K → Bool
  first j := .request j.m (.reveal j.hd j.S j.cms j.sum j.ctx j.msg)
  got _ r := r
  second j a := .request j.m (.sign j.hd (ungated j a).1 (ungated j a).2)
  got' _ _ r := r

/-! ## The four games under the schedule -/
section
open Model (Tests Counts Keys Output)
variable (x : Tests) (k : Counts) (least : Prop) (weak : Bool)
/-- The chance of a win in the masked form. First step, win and counts are those of Rime/Model/Game.lean. -/
def chance (Φ : Model.Face (Model.signer ρ W)) (A : Keys ρ W → Prog _ ((masked ρ W).Replies Φ.Rep) (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (Model.setup.via Φ.text) ((masked ρ W).host (Model.host x Φ))
    fun f s => (Model.final k least weak f s).via Φ.text).chance fun vk => (·, 0) <$> A vk
/-- The same with accept bits first (Rime/Model/FlagsGame.lean). -/
def chanceFlags (Φ : Model.Face (Model.signer ρ W)) (A : Keys ρ W → Prog _ ((flags ρ W).Replies Φ.Rep) (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (Model.Flags.opening.via Φ.text) ((flags ρ W).host (Model.Flags.host x Φ))
    fun f s => (Model.final k least weak f s.base).via Φ.text).chance fun vk => (·, 0) <$> A vk
/-- The same with bound sessions (Rime/BoundSessions/Model/Game.lean). -/
def chanceBound (Φ : _root_.Rime.BoundSessions.Model.Face (BoundSessions.Model.signer ρ W))
    (A : Keys ρ W → Prog _ ((bound ρ W).Replies Φ.Rep) (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (BoundSessions.Model.setup.via Φ.text) ((bound ρ W).host (BoundSessions.Model.host x Φ))
    fun f s => (BoundSessions.Model.final k least weak f s).via Φ.text).chance fun vk => (·, 0) <$> A vk
/-- The same with both (Rime/BoundSessions/Model/FlagsGame.lean). -/
def chanceBoundFlags (Φ : _root_.Rime.BoundSessions.Model.Face (BoundSessions.Model.signer ρ W))
    (A : Keys ρ W → Prog _ ((boundFlags ρ W).Replies Φ.Rep) (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (BoundSessions.Model.Flags.opening.via Φ.text) ((boundFlags ρ W).host (BoundSessions.Model.Flags.host x Φ))
    fun f s => (BoundSessions.Model.final k least weak f s.base).via Φ.text).chance fun vk => (·, 0) <$> A vk
end

/-- **Proposition V8.** In each of the four forms, on each face of the oracles, an adversary under the schedule wins as often
as the unfolded adversary wins the game. -/
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n) x k least weak,
  (∀ Φ A, chance x k least weak Φ A = Model.chance x Φ k least weak ((masked ρ W).unfolded A)) ∧
  (∀ Φ A, chanceFlags x k least weak Φ A = Model.Flags.chance x Φ k least weak ((flags ρ W).unfolded A)) ∧
  (∀ Φ A, chanceBound x k least weak Φ A = BoundSessions.Model.chance x Φ k least weak ((bound ρ W).unfolded A)) ∧
  ∀ Φ A, chanceBoundFlags x k least weak Φ A = BoundSessions.Model.Flags.chance x Φ k least weak ((boundFlags ρ W).unfolded A)
/-- The counts that the bounds read carry over, for each schedule. -/
def Carried : Prop := ∀ (I O M α : Type) (Rep : O → Type) (R : M → Type) (P : Schedule M R), P.Keeps I α Rep

/-- **The bound with numbers in the masked form**: Numbers of Rime/Statement.lean at the unfolded adversary B, whose moves
Q_m counts. -/
def Numbers : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ d, Premises (W := W) U i w k → Capped W → GivesUp W δ →
  ∀ weak A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) →
    let ε := unit ρ qH qM; let B : Adversary w := (masked ρ W).unfolded A; Moves B qM →
    chance checks k True weak (shakes w) A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h B) ε
      (identityTerms (W := Model.counting W h) δ d (inner h B) ε qM) ∧
    chance checks k False weak (shakes w) A ≤ partyTerms weak U i (direct B) ε (identityTerms δ d (direct B) ε qM)
/-- **The same with bound sessions**: Numbers of Rime/BoundSessions/Statement.lean. -/
def NumbersBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ d, Premises (W := W) U i w k → Capped W → GivesUp W δ →
  ∀ weak A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) →
    let ε := unit ρ qH qM; let B : BoundSessions.Adversary w := (bound ρ W).unfolded A; BoundSessions.Moves B qM →
    chanceBound checks k True weak (BoundSessions.shakes w) A ≤ ∑ h ∈ univ \ W.C,
      BoundSessions.partyTerms (W := Model.counting W h) weak U i (BoundSessions.inner h B) ε
        (BoundSessions.identityTerms (W := Model.counting W h) δ d (BoundSessions.inner h B) ε qM) ∧
    chanceBound checks k False weak (BoundSessions.shakes w) A ≤ BoundSessions.partyTerms weak U i (BoundSessions.direct B) ε
      (BoundSessions.identityTerms δ d (BoundSessions.direct B) ε qM)
/-- **Quantum adversaries**, with and without bound sessions: the exact bounds at the unfolded shadow, which is the shadow of the
quantum adversary that Keeps names. -/
def QuantumBounds : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ weak q d c qM,
    (∀ F : Quantum.Attacker _ _ ((masked ρ W).Replies (shakes w).Rep) _, F.Caps Sum.isLeft 1 q d c →
      Moves (w := w) ((masked ρ W).unfolded F.shadow) qM → chance checks k True weak (shakes w) F.shadow ≤
        exactBound δ s U i y weak ((masked ρ W).unfolded F.shadow) (Gains.quantum q d c) qM) ∧
    ∀ F : Quantum.Attacker _ _ ((bound ρ W).Replies (BoundSessions.shakes w).Rep) _, F.Caps Sum.isLeft 1 q d c →
      BoundSessions.Moves (w := w) ((bound ρ W).unfolded F.shadow) qM → chanceBound checks k True weak (BoundSessions.shakes w) F.shadow ≤
        BoundSessions.exactBound δ s U i y weak ((bound ρ W).unfolded F.shadow) (Gains.quantum q d c) qM
end Rime.TwoSigners
