import MoulinUnaided.Statement.JoinedReal
import MoulinUnaided.Statement.JoinedParts
import MoulinUnaided.Statement.JoinedWhole
import MoulinUnaided.Refused.Joined.Statement
/-! # Unaided Moulin on the engine with real messages, for the win that commands to reshare do not void

The claims of MoulinUnaided/JoinedReal, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of the file
Statement/JoinedReal, JoinedParts or JoinedWhole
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

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top. The two
claims ToSigner read the original win and have no twin here.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The counts of calls, the sizes of the added terms and the witnesses are not restated. The last claim compares the chances
with the original ones. No witness shows that a new chance is strictly larger. The comments of the definitions are the original ones. A name in
them means the definition here or in Refused/Solvers where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits naming compile)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (L : Limits) (n : ℕ)
variable {Q Γ} (A : Attacker Q Γ)
namespace Refused
/-- The chance of a forgery with `n` runs of the engine on real messages. -/
def forgery : ℝ := EngineWire.chance (rules n) L (Refused.after Q Z C R) A
/-- The bound, if `x` bounds the chance in the scheme's game, for `m` messages to honest parties and `q` calls of `G`. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compile L A
  Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B + x) +
    EngineWire.cost (rules n) L (Refused.after Q Z C R) A m q
/-- **A forger on the real engine is a forger against the scheme**, but for the terms of the engine and its channels. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n
  (A : Attacker Q Γ) m q, Z.Ok C → EngineWire.Bounded A m q → forgery L n A ≤ total L n A m q (MoulinUnaided.Refused.forgery Q C (reduce L n A))
end Refused
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits naming compile)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (L : Limits) (n : ℕ)
variable {Q Γ} (A : Attacker Q Γ)
variable (Q Γ)
variable {Q Γ L n}
variable (f : Functions) (A : Adversary (Real (joined Q Γ L n) (suite f)) (Forgery τ))
namespace Refused
/-- **The chance of a forgery on real messages in all rounds.** -/
def wireForgery : ℝ := (wired (board Q Γ L n)).adv (.random Oracle.law) C ((wired (board Q Γ L n)).bearing.unanswered 4) A
/-- The real game with the streams of the later rounds left open. -/
def leftOpen := openGame (board Q Γ L n) C (onLog ((board Q Γ L n).bearing.unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)) A
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What the later rounds cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A) + 1 / 2 ^ 149
/-- **A forger against the protocol over the board wins the game of the first part** at least as often. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n B,
  (board Q Γ L n).adv (.random Oracle.law) C ((board Q Γ L n).bearing.unanswered 4) B ≤ forgery L n (lower B)
/-- **And so solvers for the engine's LWE problems and for ML-DSA-65's own problems.** The adversary makes `k` calls of the
oracles, and `M` steps and moves in the engine, its calls of the engine's `G` among them. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n f
  (A : Adversary (Real (joined Q Γ L n) (suite f)) (Forgery τ)) m q α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Bounded f A m q → (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) k) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → k + 5580 * M ≤ 2 ^ 256 →
  let B := lower (simulator 2 A); let D := reduction Q C (reduce L n B)
  let bound (signer : ℝ) := total L n B m q (signer + Q.extra k (10 * M)) + wireCost f A
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (10 * M) / 2 ^ 512))
end Refused
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin MoulinUnaided.Joined
open EngineWire (Limits naming compileParts)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} (L : Limits) (n : ℕ)
  (A : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ))
namespace Refused
def totalParts (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L A
  Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B + x) +
    EngineWire.costParts (rules n) L (Refused.after Q Z C R) A m q
/-- **A forger on the real engine is a forger against the scheme**, with solvers that draw one part for such a call. -/
def ToSchemeByParts : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) L n
  (A : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ)) m q, Z.Ok C → EngineWire.Asks A m q →
  EngineWire.chanceParts (rules n) L (Refused.after Q Z C R) A ≤ totalParts L n A m q (MoulinUnaided.Refused.forgery Q C (reduceParts L n A))
end Refused
end MoulinUnaided.JoinedReal
end

section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits Wider naming compileParts drawingParts)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits) (n : ℕ)
variable {Q Γ} (A : Attacker Q Γ)
namespace Refused
/-- The chance of a forgery with `n` runs of the engine on this network. -/
def forgery : ℝ := EngineWire.wholeChance Φ (rules n) L (Refused.after Q Z C R) A
/-- The bound, if `x` bounds the chance in the scheme's game, for `m` messages to honest parties and `q` calls of `G`. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (drawingParts Φ A)
  Engine.Shared.trapdoorTerms ν (rules n) (Refused.drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (Refused.drawn Q Z C R) B + x) +
    EngineWire.wholeCost Φ (rules n) L (Refused.after Q Z C R) A m q
/-- **A forger on this network is a forger against the scheme**, but for the terms of the engine and its channels. -/
def ToScheme : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n
  (A : Attacker Q Γ) m q, Z.Ok C → EngineWire.Asks A m q →
  forgery Φ L n A ≤ total Φ L n A m q (MoulinUnaided.Refused.forgery Q C (reduce Φ L n A))
end Refused
end MoulinUnaided.JoinedWhole
end

section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules)
open EngineWire (Limits Wider naming compileParts drawingParts)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) (L : Limits) (n : ℕ)
variable {Q Γ} (A : Attacker Q Γ)
variable (Q Γ)
variable {Γ}
variable {Q Φ L n}
variable (f : Functions) (A : Adversary (Real (joined Q Φ L n) (suite f)) (Forgery τ))
namespace Refused
/-- **The chance of a forgery on real messages in all rounds.** -/
def wireForgery : ℝ := (wired (board Q Φ L n)).adv (.random Oracle.law) C ((wired (board Q Φ L n)).bearing.unanswered 4) A
/-- The real game with the streams of the later rounds left open. -/
def leftOpen := openGame (board Q Φ L n) C (onLog ((board Q Φ L n).bearing.unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, fresh Γ), (.empty, fun _ _ => False), []), .init _)) A
def toHash : Prog Oracle Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What the later rounds cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (toHash f A) + 1 / 2 ^ 149
/-- **A forger against the protocol over the board wins the game of the first part** at least as often. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n B,
  (board Q Φ L n).adv (.random Oracle.law) C ((board Q Φ L n).bearing.unanswered 4) B ≤ forgery Φ L n (lower B)
/-- **And so solvers for the engine's LWE problems and for ML-DSA-65's own problems.** The adversary makes `k` calls of the
oracles, and `M` steps and moves in the engine, its calls of the engine's `G` among them. -/
def Secure : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (Γ : EngineWire.Suite (Z.setup C R)) (Φ : Wider Γ) L n f
  (A : Adversary (Real (joined Q Φ L n) (suite f)) (Forgery τ)) m q α k M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Bounded f A m q → (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) k) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → k + 5580 * M ≤ 2 ^ 256 →
  let B := lower (simulator 2 A); let D := reduction Q C (reduce Φ L n B)
  let bound (signer : ℝ) := total Φ L n B m q (signer + Q.extra k (10 * M)) + wireCost f A
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  wireForgery f A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k (10 * M) / 2 ^ 512))
end Refused
end MoulinUnaided.JoinedWhole
end

namespace MoulinUnaided.Refused
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. -/
def RealLarger : Prop :=
  @JoinedReal.wireForgery ≤ @JoinedReal.Refused.wireForgery ∧
  @JoinedWhole.wireForgery ≤ @JoinedWhole.Refused.wireForgery
end MoulinUnaided.Refused
