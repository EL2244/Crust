import MoulinUnaided.Statement.QuantumWire
import MoulinUnaided.Statement.JoinedQuantumWire
import MoulinUnaided.Refused.Joined.Statement
/-! # Unaided Moulin on real messages against quantum adversaries, for the win that commands to reshare do not void

The claims of MoulinUnaided/QuantumWire and MoulinUnaided/JoinedQuantumWire, for the win in which a forgery counts under each key that an honest party generated,
whatever commands were given (see MoulinUnaided/Refused/Statement). Each definition is that of the file
Statement/QuantumWire or JoinedQuantumWire
with the same name, with the goal of Model.bearing in place of the goal of the model. The games on the engine end with
the last step of Refused/Engine/Last. Their moves and answers are the same. The solvers for ML-DSA-65's problems are the
same. The other solvers run the same code, and judge the run by the larger win where they read it.

For the forms without the engine the guard is the ideal preprocessing.
The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states.

For the forms on the engine the guard is another one.
The engine runs sessions only on the committees of a list that is fixed before the game, each with fewer than T corrupt
parties (Members.Ok). This list is the guard. It is a premise on the deployment, which parties can keep but cannot check
for fitness, and which the specification does not make. Under it the test of the ideal preprocessing on the corrupt set,
which stands at the hand-over after the final check, refuses no task for its corrupt parties (Refused/Solvers, Blind). No game plays
a move off the list. In the protocol a true move to a committee with T corrupt parties or more hands over the key, and
this win counts the forgery, unless an honest new party ends the move with the key. A holding of the line with T corrupt
parties still excuses each message (Bearing). By reading, the list keeps the line fit, which no claim states. No control
shows that the list is needed, and no witness here reshares.

Only the claims below are restated. The steps that the proofs pass through are stated here and have no top. Deep and the
witnesses read the original win and have no twin here. Refused/Solvers makes the engine's new solvers quantum programs.
The ties to code, secrecy, robustness and blame keep the loss by commands unless another folder Refused restates them.
The counts of calls, the sizes of the added terms and the witnesses are not restated. Each new win holds wherever the original
one does (Common/Threshold/Refused/Statement/Bearing) and the plays are the same, and Forms and Joined compare the chances.
No witness shows that a new chance is strictly larger. The comments of the definitions are the original ones, but for that of the joined Secure. A name in
them means the definition here or in Refused/Solvers where there is one, and else the original one. The last step of rest is not read. -/
noncomputable section
section
namespace MoulinUnaided.QuantumWire
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer root extra)
open IdealSigner (Oracle Instance Output State Table)
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (𝒜 : Forger f Q) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
namespace Refused
/-- The advantages of the solver against the PRF and of the finder of a collision of the hash of digests. -/
def solved : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (Refused.toHash f Q C A)
/-- The chance of a forgery on real messages, less those advantages, is near `R`, with the terms of the channels. -/
def Reaches (n q d h : ℕ) (R : ℝ) : Prop := Near (Refused.wireForgery f Q C 𝒜.shadow - solved f Q C 𝒜.shadow) R
  (root (τ := τ) (suite f) n q d h 2) (extra (τ := τ) (suite f) n q d h 2)
/-- **A quantum forger on real messages gives a forger over the board.** -/
def OnWire : Prop := ∀ f Q C 𝒜 n q d h M, Counts f Q 𝒜 n q d h M →
  Reaches f Q C 𝒜 n q d h (Refused.forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow))
/-- **A quantum forger on real messages** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key, or it breaks the PRF or the hash of digests. -/
def Secure : Prop := ∀ f Q C 𝒜 α n q d h M, Inside f Q 𝒜 α n q d h M → let B := caller f Q C 𝒜.shadow
  Reaches f Q C 𝒜 n q d h (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + added Q q d h M) ∧
  Reaches f Q C 𝒜 n q d h (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + searched q d h M) + added Q q d h M)
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It says nothing below about `N = 2^38`. -/
def AtStock : Prop := ∀ f Q C 𝒜 α n q d h M pre S N L, Inside f Q 𝒜 α n q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  Reaches f Q C 𝒜 n q d h (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (caller f Q C 𝒜.shadow) pre S N L + searched q d h M) + added Q q d h M)
/-- **In numbers**, at `2^140` calls, `2^128` moves, which may all be steps, and the order `2^12`. -/
def Figure : Prop := ∀ f Q C 𝒜 n q d h M, Quantum.Sized Q q d h M → n ≤ 2 ^ 128 → Counts f Q 𝒜 n q d h M →
  let B := caller f Q C 𝒜.shadow; let win := Refused.wireForgery f Q C 𝒜.shadow - solved f Q C 𝒜.shadow
  win ≤ 1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  win ≤ 1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
/-- **The game and the two solvers are those that `Common.Channels.Quantum.Played` and `Solvers` name**, at the goal of a
forgery read on the log. The finder of a collision of the hash reads the two views that the finder of digests returns. -/
def Played : Prop := ∀ f Q C (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ)),
  let goal := onLog ((model Q).bearing.unanswered 4) (fun _ => .init, (.empty, 0), .init _)
  Refused.wireForgery f Q C A = (wired (model Q)).adv (.random Oracle.law) C goal.onWire A ∧
  Same (toPrf (τ := τ) (Γ := suite f) (Refused.leftOpen f Q C A)) ((Channels.Quantum.prfLayer (τ := τ) (Γ := suite f) (model Q) C goal).run A ()) ∧
  Same (Refused.toHash f Q C A) ((fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    (Channels.Quantum.digestLayer (τ := τ) (Γ := suite f) (model Q) C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])).run A ())
end Refused
end MoulinUnaided.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer root extra)
open MoulinUnaided.QuantumWire (added searched)
open IdealSigner (Oracle Instance Output State Table)
variable (f : Functions) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {f Q Z C R n} (𝒜 : Forger f Q Z C R n) (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ))
namespace Refused
/-- The advantages of the solver against the PRF and of the finder of a collision of the hash of digests. -/
def solved : ℝ := prfMany (.random Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (Refused.leftOpen f A)) +
  collision (.random Oracle.law) (fun x => pure (f.hash x)) (Refused.toHash f A)
/-- The chance of a forgery on real messages, less those advantages, is near `x`, with the terms of the channels. -/
def Reaches (s q d h : ℕ) (x : ℝ) : Prop := Near (Refused.wireForgery f 𝒜.shadow - solved 𝒜.shadow) x
  (root (τ := τ) (suite f) s q d h 2) (extra (τ := τ) (suite f) s q d h 2)
/-- **A quantum forger on the engine and on real messages gives a forger in the game of `Joined`.** -/
def OnWire : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) s q d h M, Counts 𝒜 s q d h M →
  Reaches 𝒜 s q d h (Refused.forgery Q n (inEngine 𝒜.shadow))
/-- **It gives solvers for the engine's LWE problems**, which no claim here shows to be quantum programs, **and quantum solvers for MLWE and SelfTargetMSIS**, or a key-only forger against
ML-DSA-65 with `t` in full or a finder of its key, or it breaks the PRF or the hash of digests. -/
def Secure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) α s q d h M, Inside 𝒜 α s q d h M →
  let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow
  Reaches 𝒜 s q d h (Refused.total Q n B (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D) + added Q q d h M)) ∧
  Reaches 𝒜 s q d h (Refused.total Q n B (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer D + searched q d h M) + added Q q d h M))
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It says nothing below about `N = 2^38`, the
signatures that the forgers ask for. Their work to solve for `t₀` is not counted. -/
def AtStock : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) α s q d h M pre S N L, Inside 𝒜 α s q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  Reaches 𝒜 s q d h (Refused.total Q n (inEngine 𝒜.shadow) (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (caller 𝒜.shadow) pre S N L + searched q d h M) + added Q q d h M))
/-- **In numbers**, at `2^140` calls, `2^128` moves, which may all be steps, and the sizes of `Statement/Quantum`. The channels add `2^-87`.
`Joined.Small` bounds the terms of `total` that are no advantages, with this `2^-71`, by `2^-68`, but only for up to `2^62 + 2^55`
runs and `2^40` memberships. This claim sets no such cap, and it says nothing from about `2^82` runs on. -/
def Figure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) s q d h M, Z.Ok C → MoulinUnaided.Quantum.Sized Q q d h M → s ≤ 2 ^ 128 →
  Counts 𝒜 s q d h M → let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow; let win := Refused.wireForgery f 𝒜.shadow - solved 𝒜.shadow
  win ≤ Refused.total Q n B (1.02 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) + 1 / 2 ^ 87 ∧
  win ≤ Refused.total Q n B (1.02 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71) + 1 / 2 ^ 87
end Refused
end MoulinUnaided.Joined.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer root extra)
open MoulinUnaided.QuantumWire (added searched)
open IdealSigner (Oracle Instance Output State Table)
variable (f : Functions) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {f Q Z C R n} (𝒜 : Forger f Q Z C R n) (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ))
variable (Q Z C R n)
variable (f) {Q Z C R}
namespace Refused
/-- **The game and the two solvers are those that `Common.Channels.Quantum.Played` and `Solvers` name**, at the goal of a
forgery read on the log. The finder of a collision of the hash reads the two views that the finder of digests returns. -/
def Played : Prop := ∀ f Q Z C R n (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)),
  let goal := onLog ((board Q Z C R n).bearing.unanswered 4) 
    (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)
  Refused.wireForgery f A = (wired (board Q Z C R n)).adv (.random Oracle.law) C goal.onWire A ∧
  Same (toPrf (τ := τ) (Γ := suite f) (Refused.leftOpen f A)) ((Channels.Quantum.prfLayer (τ := τ) (Γ := suite f) (board Q Z C R n) C goal).run A ()) ∧
  Same (Refused.toHash f A) ((fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    (Channels.Quantum.digestLayer (τ := τ) (Γ := suite f) (board Q Z C R n) C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])).run A ())
end Refused
end MoulinUnaided.Joined.QuantumWire
end
