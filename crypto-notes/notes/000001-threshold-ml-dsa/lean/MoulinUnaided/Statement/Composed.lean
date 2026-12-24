import MoulinUnaided.Statement.Claims
import MoulinUnaided.Statement.Counts
import Moulin.IdealSigner.Statement
/-! # Unaided Moulin over ideal preprocessing and ideal channels, down to ML-DSA-65's own problems

This joins the step to the ideal signer with the bound on the ideal signer, which `Composes` takes as a premise. `Moulin.IdealSigner.Main` proves that bound,
and `MoulinUnaided/Secure/Main` puts it in. The solvers'
advantage enters at the power `(511/512)(1 - 1/α)`, and `Small` bounds the added terms. The range is that of the bound on the
ideal signer: `2^60` attempts and `2^61` batches. The adversary is classical. It makes `n` calls
of the oracles and `M` other moves, and the reduction around it makes `n + 462 M` calls and sends `96 M` messages. The solvers
are those of `Moulin.IdealSigner`, run around that reduction. What is ideal and what is left out is listed in `Scheme`, `Prep` and
`Moulin.IdealSigner.Statement`. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Moulin

variable (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
/-- The caller of the ideal signer that the two steps make of `A`. -/
def reduction : IdealSigner.Adversary := Core.simulator Q (toCore Q C A)
/-- The calls of `H` that the games on collisions count: those of the reduction, and 64 for each of its messages, for the first step of a game and for the last. -/
def hashed (n M : ℕ) : ℝ := n + 462 * M + 64 * (96 * M + 2)
/-- The chance that two messages have one `μ`, and `P^-3` for each check, load and attempt. -/
def Caps.extra (n M : ℕ) : ℝ := hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 + Q.checks
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's calls and moves. -/
def Within (α : ℝ) (n M : ℕ) : Prop := Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧
  (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M ∧ n + 558 * M ≤ 2 ^ 256
/-- **A forger against the scheme** gives solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a
key-only forger against ML-DSA-65 with `t` in full or a finder of its key. -/
def Secure : Prop := ∀ Q C A α n M, Within Q A α n M →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
/-- The same, given the bound on the ideal signer. -/
def Composes : Prop := IdealSigner.Classical → Secure
/-- **In numbers.** At `2^22` resharings, `2^55` batches, `2^60` attempts and `2^180` calls and moves, the added terms stay below
`2^-71`. -/
def Small : Prop := ∀ (Q : Caps) n M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 →
  n + M ≤ 2 ^ 180 → Q.extra n M ≤ 1 / 2 ^ 71
end MoulinUnaided
