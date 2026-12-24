import Refine.MoulinUnaided.Statement.Game
import MoulinUnaided.Refused.Forms.Statement
/-! # The games on the code of unaided Moulin, for the win that commands to reshare do not void

The claims of Statement/Game on forgery, for the win of MoulinUnaided/Refused/Statement, in which a forgery counts under each key
that an honest party generated, whatever commands were given. Each definition is the original one with the same name, with
the goal of Model.bearing in place of the goal of the model. The code, the relay and the limits of the original claims stay.
Only the wins on forgery change.

The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.
The crate keeps no such list. The games run the calls of moulin-unaided that form the messages of a resharing, but not its module
reshare, whose test of a new committee does not read who is fit, so the caller carries this premise.

Only the claims below are restated. The witnesses are not restated, and none shows that the game on the code can be won. The clause on delivery is the original one, and one command to
reshare toward an unfit committee still voids delivery. No witness shows that a new chance is strictly larger, and no
control shows that the test is needed. "Them" in a comment means the machines on code. The comments of the definitions are the original ones. A name in them means the
definition here where there is one, and else the original one. -/
noncomputable section
section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Result Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided moulin_unaided moulin_mpc Finset Classical Function
open Refine.Feed
namespace Refused
/-- The chance of a forgery against them, when E answers the oracles. -/
def codeForgery (σ : Setup) (Q : Caps) (E : Env IdealSigner.Oracle IdealSigner.Oracle.Answer) (C : Finset ℕ)
    (A : Adversary (onCode σ Q).scheme (Forgery τ)) : ℝ :=
  (capped _ Q).adv E C ((capped _ Q).bearing.unanswered 4) A
/-- **The game on the code is the model's game**, for forgery and for delivery, with random oracles and with any fixed
answers, if the set-up is lenient. -/
def SameGame : Prop := ∀ σ Q C E, σ.lenient → E = .random IdealSigner.Oracle.law ∨ (∃ g, E = .fixed g) →
  (∀ A, codeForgery σ Q E C A = (model Q).adv E C ((model Q).bearing.unanswered 4) ((onCode σ Q).relay A)) ∧
  ∀ A, codeDelivery σ Q E C A = (model Q).adv E C (model Q).delivered ((onCode σ Q).relay A)
/-- **The bounds carry over.** In a lenient set-up, a forger against the code with n calls of the oracles and M other moves gives
the solvers of MoulinUnaided.Secure. -/
def Carried : Prop := ∀ σ Q C (A : Adversary (onCode σ Q).scheme (Forgery τ)) α n M, σ.lenient → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 558 * M ≤ 2 ^ 256 →
  let B := reduction Q C ((onCode σ Q).relay A); let won := codeForgery σ Q (.random IdealSigner.Oracle.law) C A
  won ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + Q.extra n M ∧
  won ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M
/-- **With random oracles the game on the code is the model's there too**, so each bound on wireForgery bounds it. -/
def SameWire : Prop := ∀ σ f Q C (A : Adversary (onWire σ f Q).scheme (Forgery τ)), σ.lenient →
  (capped _ Q).adv (.random IdealSigner.Oracle.law) C ((capped _ Q).bearing.unanswered 4) A = MoulinUnaided.Refused.wireForgery f Q C ((onWire σ f Q).relay A)
end Refused
end Refine.MoulinUnaided
end

namespace Refine.MoulinUnaided.Refused
/-- For each argument, the chances on the code are at least those of the games as they stand, over ideal channels and on
real messages. -/
def Larger : Prop := @Refine.MoulinUnaided.codeForgery ≤ @codeForgery ∧
  ∀ σ f Q C E (A : Common.Threshold.Adversary (Refine.MoulinUnaided.onWire σ f Q).scheme (Common.Threshold.Forgery _root_.MoulinUnaided.τ)),
    (_root_.MoulinUnaided.capped _ Q).adv E C ((_root_.MoulinUnaided.capped _ Q).unanswered 4) A ≤ (_root_.MoulinUnaided.capped _ Q).adv E C ((_root_.MoulinUnaided.capped _ Q).bearing.unanswered 4) A
end Refine.MoulinUnaided.Refused
