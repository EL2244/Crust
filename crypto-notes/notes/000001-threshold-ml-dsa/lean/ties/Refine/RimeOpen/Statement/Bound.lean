import Refine.RimeOpen.Statement.Game
import Rime.OpenForm.Statement.Bound
/-! # The bound on forgery in the open form, for the code

The right sides are those of Rime/OpenForm/Statement/Bound.lean for the adversary behind the front. They read the inner game at four times
the messages and at 2 Q_off + 1 offers, add a term for zero outputs of the hash, and sum over the honest parties where some
party made at most Q_g runs. Their terms are MLWE at the law of a piece, SelfTargetMSIS or a forgery from the key alone,
MSIS for the strong win, ML-KEM-1024, F on fresh keys and as streams, and forgeries under identity and session keys.

The wins. Weak: no honest party revealed on the message. Released means opened here (Open.Given): a point is given away
once all honest signers of a session revealed on its message, and one honest Sign passed its checks on seeds and
signatures. So a signature on an attempt that a signer excused, refused or was never asked for is no win. Strong is
released, or two strings on one point. It is not strong unforgeability: one session excuses one signature on each of up
to K points.

Limits:
* SHAKE256 and SHAKE128 are random oracles. The premise asks that the outside calls compute the game's tables, which no
  single instance does, that with the bodies of hash.rs included. A call of a hash shows the bytes that the
  specification reads at that input, and no more. F, ML-DSA-87 and ML-KEM-1024 are fixed functions, apart from the tables.
* Fewer than T parties are corrupt, from the start. Each signature that ML-DSA-87 returns verifies.
* The host names one description for a seed, gives uniform fresh bytes, hides why a call refused, and copies no state. A
  repeat of Offer's fresh bytes, or a copied commitment, can show the share. The compiler enforces single use, and the translation does not see it.
* A win asks that the run kept the counts k, which no code keeps. So a host must cap them, and above all the runs of key
  generation, which the adversary starts: one term reaches 1 at Q_g = Q_run = 2^64 and 2^128 calls of the hashes.
* The left side is the chance of a win where each honest seed gives an identity key and no session seed fails to give a
  key. No claim bounds the chance of these failures.
* Identity and session keys enter by the game in which the forger names rnd. Statement/Numbers gives the classical
  bound with numbers. At T = N the terms for MLWE and for the end are divided by a rate p_pass that has no lower bound.
* The reductions draw from exact laws, some of them conditioned. The counts bound calls and messages, and no running time.
  Rime/OpenForm/Statement/Solvers.lean gives the calls of the reductions, up to about 2^40 of their own for each message at 480
  tries, and their limits. -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
open Common Rime.Bound Rime.Keygen
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}
/-- A quantum adversary calls both hashes in superposition and sends classical messages. Its chance is that of its shadow
(Quantum/Statement/Model.lean). -/
abbrev Foe (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) :=
  Quantum.Attacker (Outer.Keys ℓ (φ.world κ)) ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (Forgery (G φ κ))
/-- The adversary of the model with the registers and first vector of F, whose tree is that of F under the front. -/
def Foe.lifted (F : Foe φ κ) :
    Quantum.Attacker (Outer.Keys ℓ (φ.world κ)) ((face φ κ).O ⊕ Outer.Move ℓ (φ.world κ)) (Outer.Replies (face φ κ)) (Forgery (G φ κ)) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) Front.start⟩
/-- The front keeps every bound on gains. The game answers a call of a hash from one cell of the tables and keeps its state.
The lifted adversary is the adversary behind the front, with the same counts, and stays in the usual model if F does. -/
def Lifts : Prop := ∀ (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n),
  (∀ (α : Type) (A : Player φ κ α) (v : Gains), v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h
/-- The bound holds for an adversary of the code with N messages: at gains that bound it, at the gains of q classical calls,
and against quantum adversaries, for each win, where the party h or some honest party made at most Q_g runs. Fit says that
h is honest, U holds the corrupt parties, i deals the piece that U misses, Q_run is at most 2^256, and returned signatures
verify. The right sides rest on definitions under Rime/Proof, and Rime/OpenForm/Statement/Numbers.lean names their terms. -/
def Bounded : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∀ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ (U : PieceSet (G φ κ)) i (y : Choice), Fit U i → y.Ok → ∀ k, Outer.Covers (φ.world κ) k →
  ∀ win N (A : Player φ κ (Forgery (G φ κ))) (v : Gains), Sends Sum.isLeft A N →
    (Pos v ∧ v.Bounds Sum.isLeft A ∨ (∃ q, v = .counted q ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) q) ∨
      ∃ (F : Foe φ κ) (q d h : ℕ), v = .quantum q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) →
    chance code k False win A ≤ Outer.atParty (w := wire φ κ) U i y win (toModel A) v (2 * N) ∧
      chance code k True win A ≤ Outer.atFewest (w := wire φ κ) U i y win (toModel A) v (2 * N)
end Rime.Tie.OpenTie.Code
