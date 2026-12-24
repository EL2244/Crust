import MoulinUnaided.Statement.Quantum
import MoulinUnaided.Statement.Composed
import Common.Threshold.Refused.Statement.Bearing
/-! # Unaided Moulin over ideal preprocessing: refused or ignored commands to reshare do not void the bounds

In the game of Statement/Claims, one command to reshare toward a committee with T corrupt parties, sent to an honest party
beside T - 1 corrupt ones, makes the key count as lost, also if the party ignores it or takes it in the role of a new
party. No forgery counts after it. Here a forgery counts under each key that an honest party generated, whatever commands
were given. The scheme, the play, the moment at which a message counts as signed, the reductions and the bounds are those
of the claims as they stand.

The resource refuses each session on a committee with T corrupt parties or more (Prep.name).
No real party can make this test, since it reads the corrupt set. It stands for a premise on the deployment: no honest
holder deals toward such a committee, and no honest party runs another session on one, as with a list of fit committees
that is fixed ahead (Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. In the protocol
a true move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the
move with the key. By reading, the same test keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.

Only the claims below are restated here. Refused/Forms restates the endings AtStock and Figure, many keys, sampled masks
and real messages, and Refused/Late restates lists, the release and the strong form. The engine, the ties to code, secrecy,
robustness and blame keep the loss by commands unless another folder Refused restates them. -/
noncomputable section
namespace MoulinUnaided.Refused
open Classical Common Common.Threshold Moulin

/-- The chance of a forgery, where no command makes the key count as lost. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random IdealSigner.Oracle.law) C ((model Q).bearing.unanswered 4) A
/-- MoulinUnaided.ToCore and MoulinUnaided.Online for this chance, which is at least the chance in the game as it stands. -/
def Online : Prop := ∀ Q C A, MoulinUnaided.forgery Q C A ≤ forgery Q C A ∧ (Q.names = 1 →
  forgery Q C A ≤ (Core.game Q).chance (toCore Q C A) ∧
  forgery Q C A ≤ (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks)
/-- MoulinUnaided.Secure for this chance. -/
def Secure : Prop := ∀ Q C A α n M, Within Q A α n M →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
open _root_.MoulinUnaided.Quantum in
/-- MoulinUnaided.Quantum.Secure for this chance. -/
def QuantumSecure : Prop := ∀ Q C 𝒜 α q d h M, Inside Q 𝒜 α q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + searched q d h M) + added Q q d h M
/-- The game of this chance as code around the adversary. -/
def game (Q : Caps) (C : Finset ℕ) := { MoulinUnaided.Quantum.game Q C with last := (model Q).bearing.unanswered 4 }
open _root_.MoulinUnaided.Quantum _root_.Quantum in
/-- MoulinUnaided.Quantum.Played for this chance: the chance of the shadow is the chance by Born's rule. -/
def Played : Prop := ∀ Q C, (∀ A, forgery Q C A = (Env.random IdealSigner.Oracle.law).Pr ((Refused.game Q C).run A ())) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random IdealSigner.Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (Refused.game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
end MoulinUnaided.Refused
