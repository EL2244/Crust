import MoulinUnaided.Statement.AdaptiveReduction
import MoulinUnaided.Statement.Composed
/-! # Adaptive corruption, down to ML-DSA-65's own problems

The counts and the added terms are those of the static claim in `Composed`, but that a check may name one value for each
party of the largest committee. The adversary is classical. The claims speak of the model in `Adaptive`: one key generation,
ideal preprocessing and an ideal board. No claim realizes that board under corruption during the game, and the steps from
real channels and from the engine are proved in proofs/adaptive-moulin-unaided.md (sections 6.1 and 6.2) and not in Lean. -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin

/-- **The step to the core** makes at most 42 calls of the oracles and 12 other calls for a move. -/
def Cheap : Prop := ∀ Q, Light Move.isOracle Core.Call.isOracle (host Q) 42 12
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ'))
/-- The caller of the ideal signer that the two steps make of `A`. -/
def reduction : IdealSigner.Adversary := Core.simulator Q (toCore Q C A)
/-- **An adaptive forger** with `n` calls of the oracles and `M` other moves gives solvers for MLWE and SelfTargetMSIS at the
parameters of ML-DSA-65, and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. -/
def Secure : Prop := ∀ Q C A α n M, IdealSigner.Range Q.signer α → (∀ i, Law.Calls Move.isOracle (A i) n) →
  Sends Move.isOracle A M → n + 558 * M ≤ 2 ^ 256 →
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
/-- The same, given the bound on the ideal signer. -/
def Composes : Prop := IdealSigner.Classical → Secure
/-- **In numbers.** For committees of up to 128 parties, at `2^22` resharings, `2^55` batches, `2^60` attempts and `2^180` calls and
moves, the added terms stay below `2^-69`. -/
def Small : Prop := ∀ (Q : Caps) n M, Q.names ≤ 128 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 →
  n + M ≤ 2 ^ 180 → Q.extra n M ≤ 1 / 2 ^ 69
end MoulinUnaided.Adaptive
