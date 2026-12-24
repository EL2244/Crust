import MoulinUnaided.Statement.Joined
import MoulinUnaided.Statement.JoinedQuantum
import MoulinUnaided.Statement.JoinedWire
import MoulinUnaided.Statement.JoinedMany
import MoulinUnaided.Statement.JoinedKeys
import MoulinUnaided.Refused.Forms.Statement
import MoulinUnaided.Refused.Engine.Last
/-! # Unaided Moulin on the engine, for the win that commands to reshare do not void

The claims of MoulinUnaided/Joined, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of the file
Statement/Joined, JoinedQuantum, JoinedWire, JoinedMany or JoinedKeys
with the same name, with the goal of Model.bearing in place of the goal of the model. The games on the engine end with
the last step of Refused/Engine/Last. Their moves and answers are the same. The solvers for ML-DSA-65's problems are the
same. The other solvers run the same code, and judge the run by the larger win where they read it.

The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Refused/Solvers, Blind). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). By reading, the list keeps the line fit, which no claim states. No control
shows that the list is needed, and no witness here reshares.

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top. WireToSigner,
Many.OneKey and Many.ToScheme read the original game and have no twin here. Refused/Solvers makes the engine's new solvers
quantum programs.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The counts of calls, but for those in Many.QuantumSecure, the sizes of the added terms and the witnesses are not restated. The last claim compares the chances
with the original ones. No witness shows that a new chance is strictly larger. The comments of the restated definitions are the original ones, but for those of
after and of the quantum Secure. A name in
them means the definition here or in Refused/Solvers where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Outputs Crs Tossed)
open MoulinUnaided.Layout (unlisted)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)
namespace Refused
/-- The game after the final check. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).afterWith layout (last Q Z C R)
/-- The chance of a forgery against the joined protocol. -/
def forgery (n : ℕ) (A : Attacker Q Z C R) : ℝ := ((after Q Z C R).real (rules n)).chance A
/-- The game after the final check with this program. The engine's solvers run this form. -/
abbrev drawn (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q Z C R).afterWith layout (last Q Z C R)
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (n : ℕ) (A : Attacker Q Z C R) (x : ℝ) : ℝ := (drawn Q Z C R).trapdoorTerms (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((drawn Q Z C R).hidingTerms (rules n) A + x)
/-- **The functionality shows no more than the scheme's preprocessing.** -/
def Translates : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B, Z.Ok C →
  (after Q Z C R).ideal.chance B ≤ MoulinUnaided.Refused.forgery Q C (translate Q B)
/-- **A forger against the joined protocol is a forger against the scheme**, but for the engine's terms. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery Q n A ≤ total Q n A (MoulinUnaided.Refused.forgery Q C (reduce Q n A))
/-- **Down to the ideal signer.** -/
def ToSigner : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C → Q.names = 1 →
  forgery Q n A ≤ total Q n A ((IdealSigner.game Q.signer .message).chance (reduction Q C (reduce Q n A)) + Q.checks)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery against ML-DSA-65**, for an adversary with `k` calls of the
oracles and `M` other moves. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + 558 * M ≤ 2 ^ 256 →
  let B := reduction Q C (reduce Q n A)
  forgery Q n A ≤ total Q n A (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + Q.extra k M) ∧
  forgery Q n A ≤ total Q n A (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
end Refused
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
namespace Refused
/-- The real game as code around the adversary. -/
def game : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Crs (Z.setup C R) × World (Z.setup C R) × (Refused.after Q Z C R).σ
  first _ := do let s ← Engine.draws Engine.crs; let y ← (Refused.after Q Z C R).init; pure ((y.1, s), s, ⟨[], [], [], []⟩, y.2)
  host x t := (fun r => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.answer (rules n) t.1 (Engine.real (rules n) t.1) x t.2.1)).serve (Refused.after Q Z C R).around t.2.2
  last f t := (model Q).bearing.unanswered 4 f t.2.2.1.1
end Refused
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {Q Z C R} (𝒜 : Forger Q Z C R)
namespace Refused
/-- **The chance of the shadow is the chance by Born's rule**, on tables that are drawn whole. -/
def Played : Prop := ∀ Q Z C R n, (∀ A, Refused.forgery Q n A = (Env.random Oracle.law).Pr ((game Q Z C R n).run A ())) ∧
  Law.Pointwise (isOracle Q) (fun _ => true) 1 (game Q Z C R n).host ∧
  ∀ (𝒜 : Forger Q Z C R) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps (isOracle Q) 1 q d h →
    Refused.forgery Q n 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q Z C R n)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **A quantum forger on the engine** gives solvers for the engine's LWE problems, which no claim here shows to be quantum programs, and quantum solvers for MLWE and SelfTargetMSIS, or
a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. `MoulinUnaided.Quantum.Solvers` names the last ones, around `lifted`. -/
def Secure : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 558 * M ≤ 2 ^ 256 → let B := (MoulinUnaided.Quantum.circuit Q C (lifted n 𝒜 h) h M).shadow
  Refused.forgery Q n 𝒜.shadow ≤ Refused.total Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) +
    MoulinUnaided.Quantum.added Q q d h M) ∧
  Refused.forgery Q n 𝒜.shadow ≤ Refused.total Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + MoulinUnaided.Quantum.searched q d h M) + MoulinUnaided.Quantum.added Q q d h M)
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It covers classical forgers (`Covers`) at the cubic term.
`MoulinUnaided.Quantum.Carries` names the forgers, and `Common.LowBits` says which `N` and `L` make the added terms small. -/
def AtStock : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M pre S N L, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 558 * M ≤ 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 →
  Refused.forgery Q n 𝒜.shadow ≤ Refused.total Q n 𝒜.shadow (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (MoulinUnaided.Quantum.circuit Q C (lifted n 𝒜 h) h M).shadow pre S N L + MoulinUnaided.Quantum.searched q d h M) +
    MoulinUnaided.Quantum.added Q q d h M)
/-- **In numbers**, at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. `Joined.Small` bounds the
terms of `total` that are no advantages, with this `2^-71`, by `2^-68`, for up to `2^62 + 2^55` runs and `2^40` memberships. -/
def Figure : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Z.Ok C → MoulinUnaided.Quantum.Sized Q q d h M → Counts 𝒜 q d h M →
  let B := (MoulinUnaided.Quantum.circuit Q C (lifted n 𝒜 h) h M).shadow
  Refused.forgery Q n 𝒜.shadow ≤ Refused.total Q n 𝒜.shadow (1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) ∧
  Refused.forgery Q n 𝒜.shadow ≤ Refused.total Q n 𝒜.shadow (1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
end Refused
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Outputs Crs Tossed World Top)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {Q Z C R n}
variable (f : Functions) (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ))
namespace Refused
/-- The chance of a forgery on the engine and on real messages. -/
def wireForgery : ℝ := (wired (board Q Z C R n)).adv (.random Oracle.law) C ((wired (board Q Z C R n)).bearing.unanswered 4) A
/-- The real game with the streams of honest pairs left open, on which the solvers for the PRF and the hash run. -/
def leftOpen := openGame (board Q Z C R n) C (onLog ((board Q Z C R n).bearing.unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)) A
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A) + 1 / 2 ^ 149
/-- **A forger against the protocol over the board wins the game of `Joined`** at least as often. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) B,
  (board Q Z C R n).adv (.random Oracle.law) C ((board Q Z C R n).bearing.unanswered 4) B ≤ forgery Q n (lower B)
/-- **A forger on real messages gives one in the game of `Joined`.** -/
def OnWire : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)),
  Bounded f A → wireForgery f A ≤ forgery Q n (lower (simulator 2 A)) + wireCost f A
/-- **And so solvers for the engine's LWE problems and for ML-DSA-65's own problems.** The adversary makes `k` calls of the
oracles, and `M` steps and moves in the engine. -/
def WireSecure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f
  (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)) α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Bounded f A → (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) k) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → k + 2790 * M ≤ 2 ^ 256 →
  let B := lower (simulator 2 A); let D := reduction Q C (reduce Q n B)
  let bound (signer : ℝ) := total Q n B (signer + Q.extra k (5 * M)) + wireCost f A
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (5 * M) / 2 ^ 512))
end Refused
end MoulinUnaided.Joined
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)
namespace Refused
/-- The game after the final check. The functionality draws by `redrawn`. -/
def later : Engine.After (rest Q Z C R).face (Forgery τ) := { Refused.after Q Z C R with
  enter v e := admit G Q Z C R v.sid (taskOf v.key e.t) (Live e.t (unlisted e.told)) (handed v (Engine.honestPart e))
  answer := fun
    | .inr (some v, .final a u out), w => if Engine.Consistent layout w.2 a u out then
        admit G Q Z C R v.sid (taskOf v.key a.t) (Live a.t (unlisted out.told)) (redrawn v a u out) w else pure (none, w)
    | x, w => (Refused.after Q Z C R).answer x w }
end Refused
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)
variable {Q Z C R} (n : ℕ) (A : Attacker Q Z C R)
namespace Refused
/-- The chance of a forgery under any key, for at most `n` runs of the engine. -/
def forgery : ℝ := ((later G Q Z C R).real (rules n)).chance A
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (x : ℝ) : ℝ := (later G Q Z C R).trapdoorTerms (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((later G Q Z C R).hidingTerms (rules n) A + x)
/-- **The functionality shows no more than the preprocessing of the scheme with many keys.** -/
def Translates : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (later G Q Z C R).ideal.chance B ≤ Refused.forgeryMany G Q C (translate G B)
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery for each guess.** The adversary
makes `k` calls of the oracles and `M` other moves. -/
def Secure : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  Q.names = 1 → IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + 1155 * M ≤ 2 ^ 256 → let B g := reduction Q C (atKey g C (reduce G n A)); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgery G n A ≤ total G n A (∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (k + 39 * M) (2 * M)) ∧
  forgery G n A ≤ total G n A (∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (k + 39 * M) (2 * M) / 2 ^ 512) +
    G * Q.extra (k + 39 * M) (2 * M))
end Refused
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)
variable {Q Z C R} (n : ℕ) (A : Attacker Q Z C R)
open _root_.Quantum Joined.Quantum
namespace Refused
/-- **A quantum forger under any key.** The reduction and the engine's solvers are quantum programs with the adversary's quantum
calls and layers, and the scheme's terms are paid once for each guess. -/
def QuantumSecure : Prop := ∀ G Q Z C R n (𝒜 : Forger Q Z C R) f α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 1155 * M ≤ 2 ^ 256 → let B := lifted G n 𝒜 f h; let K := later G Q Z C R
  (B.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle B.shadow M ∧ ∀ i, Same (reduce G n 𝒜.shadow i) (B.shadow i)) ∧
  ((∀ r, Runs 𝒜 (K.forTrapdoor (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solving (rules n) i back Engine.forCk) q d h M ∧
    (∀ j, Runs 𝒜 (K.solving (rules n) i back (Engine.forRk j)) q d h M) ∧ Runs 𝒜 (K.solving (rules n) i back Engine.forUk) q d h M ∧
    Runs 𝒜 (K.solving (rules n) i back Engine.forSk) q d h M) ∧
  forgery G n 𝒜.shadow ≤ total G n 𝒜.shadow (∑ g ∈ range G, IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer
    (MoulinUnaided.Quantum.circuit Q C (MoulinUnaided.Quantum.guessing g C B f h M) (h + 39 * M) (2 * M)).shadow) +
      G * MoulinUnaided.Quantum.added Q q d (h + 39 * M) (2 * M))
end Refused
end MoulinUnaided.Joined.Many
end

section
namespace MoulinUnaided.Joined
open Classical Common Common.Threshold Common.Channels Moulin Finset
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} (f : Functions) {K₀ X : Type} [Fintype K₀] [Inhabited K₀]
  [AddCommGroup (Octets 32)] {κ : Capsule K₀} {σ : Slots} (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n))
  (A : Keyed (joined Q Z C R n) (suite f) κ σ X (Forgery τ))
namespace Refused
/-- The real game as the network of the exchange. The key of a handle is that of its slot. -/
def network : Network κ σ Oracle Oracle.Answer X (Octets 32) := exchanged (τ := τ) (Γ := suite f) slot
  (openKeyed (board Q Z C R n) C (onLog ((board Q Z C R n).bearing.unanswered 4)
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)) A)
/-- The chance of a forgery under exchanged keys. -/
def keyedForgery : ℝ := (Env.random Oracle.law).Pr (realKeys F₀ (network f slot A))
/-- What the exchange costs for each slot: a failure of decapsulation, IND-CCA of the KEM, and the PRF under one key. -/
def keyTerms : ℝ := let E := Env.random Oracle.law; let N := network f slot A
  σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F₀ N m) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n
/-- **A classical forger on the engine, on real messages and under exchanged keys** gives solvers for the KEM, the PRF, the hash
of digests, the engine's LWE problems, and MLWE and SelfTargetMSIS, or a key-only forger or key finder. It makes `k` calls of the
oracles, `M` steps and moves in the engine, at most `2^72` steps and at most `2^180` calls of the hash of commitments. -/
def KeyedSecure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) f (K₀ X : Type) [Fintype K₀] [Inhabited K₀]
  [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots) (F₀ : K₀ → Half κ σ X → Octets 32) (slot : (suite f).Handle → Option (Fin σ.n))
  (A : Keyed (joined Q Z C R n) (suite f) κ σ X (Forgery τ)) α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') →
  (∀ w, (A w).Calls (· matches .inl (.step ..)) (2 ^ 72)) → (∀ w, (A w).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => true) false fun _ => false) fun _ => false) k) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) true fun _ => true) fun _ => false) M) → k + 2790 * M ≤ 2 ^ 256 →
  let A' := alone (τ := τ) (Γ := suite f) F₀ A; let B := lower (simulator 2 A'); let D := reduction Q C (reduce Q n B)
  let bound (signer : ℝ) := total Q n B (signer + Q.extra k (5 * M)) + wireCost f A' + keyTerms f F₀ slot A
  keyedForgery f F₀ slot A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  keyedForgery f F₀ slot A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (5 * M) / 2 ^ 512))
end Refused
end MoulinUnaided.Joined
end

namespace MoulinUnaided.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def JoinedLarger : Prop :=
  @Joined.forgery ≤ @Joined.Refused.forgery ∧
  @Joined.Many.forgery ≤ @Joined.Many.Refused.forgery ∧
  @Joined.wireForgery ≤ @Joined.Refused.wireForgery ∧
  @Joined.keyedForgery ≤ @Joined.Refused.keyedForgery
end MoulinUnaided.Refused
