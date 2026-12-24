import MoulinUnaided.Adaptive.Refused.Statement
import Common.Threshold.Refused.Statement.Roles
/-! # Unaided Moulin under adaptive corruption: consent in the old role alone

The rest of a command to reshare names the role. Here only commands in the old role count as consent toward the loss of
the key. The key counts as lost if its first committee ends with T corrupt parties or more, or if such commands, given to
members that reach T with the corrupt ones (one beside T - 1), lead to a committee that does. They count also if the
party refuses them or holds no share. This win reads the log alone, and it is weaker than that of
Adaptive/Refused/Statement, which reads the resource and does not count a command that cannot start a session. Its chance lies under the chance
there, so each bound there is a bound here. The static games have no such file: their bounds rest on the resource's test
of the corrupt set and do not depend on the role. Commands to join still count as consent on the
line, as in the game as it stands. No control shows that the claim needs the role. Level 0, secrecy, real messages and the
engine are not covered. -/
noncomputable section
namespace MoulinUnaided.Adaptive.Refused.Roles
open Common Common.Threshold Moulin

/-- The command names the role of an old party. -/
def old (a : Adaptive.Aux) : Prop := ∃ sid o S, a = .reshare sid o S false
/-- The chance of a forgery, where commands in the old role alone count as consent toward the loss of the key. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ')) : ℝ :=
  (model Q).adv (.random IdealSigner.Oracle.law) C ((model Q).forgedBy old fun w => (model Q).New w (Sent w) false 4) A
def Between : Prop := ∀ Q C A, Adaptive.forgery Q C A ≤ forgery Q C A ∧ forgery Q C A ≤ Refused.forgery Q C A
end MoulinUnaided.Adaptive.Refused.Roles
