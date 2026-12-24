import MoulinUnaided.Statement.Reduction
/-! # Unaided Moulin over ideal preprocessing and ideal channels

A forgery counts at the highest level of the hierarchy: a message is signed only if each honest signer of one request
sent the first online message for it. The adversary calls the oracles classically, and has no bound on its time or calls.
The claims end at the ideal signer, which shows all of `t`. `Moulin.IdealSigner` states a bound for it. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Moulin

/-- The chance of a forgery against the scheme, with `H`, ExpandA and the hash of the weights as random oracles. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random IdealSigner.Oracle.law) C ((model Q).unanswered 4) A
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ Q C A, Q.names = 1 → forgery Q C A ≤ (Core.game Q).chance (toCore Q C A)
/-- **A forger against the scheme wins against the ideal signer**, but for `P^-3` for each check, load and attempt. -/
def Online : Prop := ∀ Q C A, Q.names = 1 →
  forgery Q C A ≤ (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks
end MoulinUnaided
