import Block.Statement.Composed
import Common.Threshold.Refused.Statement.Bearing
import Block.Sets.Statement.Reduction
/-! # Blocks over ideal preprocessing at all key sets, down to ML-DSA-65's own problems

This is Lemma J5 of `proofs/block-sessions.md`, the step from sessions to the ideal signer, at the key sets 4, 5 and 6, over ideal preprocessing, a trusted coin and
ideal channels, joined with Theorem A′. At key set 4 one key serves blocks of two parameter sets, and each block picks with a centred row on the file of
its session. The adversary is static, and classical here (`Statement/Quantum` has quantum calls). There is one key generation. A forgery counts at the highest level of the hierarchy: a message is
signed only if each honest signer of one request sent round 1 for it. It counts under each key that an honest party generated, whatever commands to
reshare were given, on the premise on fit committees in the header of `Block.Refused.Statement`. The adversary makes `n` calls of the oracles and `M`
other moves, and the reduction around it makes `n + 462 M` calls of the oracles and `48 M` other calls to the signer. The added terms are those of
`Block.Statement.Composed`. The limits of `Block.Signer.Statement` hold, so at key set 4 the claims have content for a cheap rule alone.
At key sets 5 and 6 the parties' code is that of `Block`, so the new content is key set 4. Both endings stop short of the standard's own game.

That all honest parties of a session hold one set and one file, fixed before `W` opens, is built into the game (`Statement/Scheme`). The claims rest on
it, since a file that is named later allows a forgery. Left out: the engine, which `proofs/block-sessions.md` pairs with key set 4 in rows that Lean does not
have; the toss and the write of the coin, which are the new part of Theorem B′; real messages; the reading of a file and its hash; late approval, which is in `Late/Statement`;
many keys; the sampler of wide masks; the rate of signing under a rule. -/
noncomputable section
namespace Block.Sets
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Loss bound lines18)
open BlockSigner (toLattices toForgery)
attribute [local instance] lines18
variable [U : Rules] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))

/-- The chance of a forgery against the scheme, with `H`, ExpandA and the hash of the weights as random oracles. -/
def forgery : ℝ := (model Q).adv (.random IdealSigner.Oracle.law) C ((model Q).bearing.unanswered 4) A
/-- The caps of the ideal signer. -/
def signer : BlockSigner.Caps := ⟨Q.resharings, Q.attempts, U.coins⟩
/-- One value for each check, and a cap on blocks that is the sum of the caps on coins. -/
def Fits : Prop := Q.names = 1 ∧ Q.blocks = (signer Q).blocks U.D
/-- The caller of the ideal signer that the two steps make of `A`. -/
def reduction : BlockSigner.Adversary := Core.simulator Q (toCore Q C A)
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ [Rules] Q C A, Q.names = 1 → forgery Q C A ≤ (Core.game Q).chance (toCore Q C A)
/-- **The core shows no more than the ideal signer**, but for `P^-3` for each value named in a check, each load and each attempt. -/
def Simulated : Prop := ∀ [U : Rules] Q A, Q.blocks = (signer Q).blocks U.D →
  (Core.game Q).chance A ≤ (BlockSigner.game U.D U.R (signer Q) .message).chance (Core.simulator Q A) + Q.checks
/-- **A forger against the scheme wins against the ideal signer**, but for `P^-3` for each check, load and attempt. -/
def Online : Prop := ∀ [U : Rules] Q C A, Fits Q →
  forgery Q C A ≤ (BlockSigner.game U.D U.R (signer Q) .message).chance (reduction Q C A) + Q.checks
/-- **The reduction** makes `n + 462 M` calls of the oracles and `48 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ [Rules] Q C A n M, (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  (∀ i, Law.Calls BlockSigner.Call.isOracle (reduction Q C A i) (n + 462 * M)) ∧ Sends BlockSigner.Call.isOracle (reduction Q C A) (48 * M)
/-- The claim when the caps on coins allow at most `N` attempts in all and at most `2^60` attempts are requested: solvers for MLWE and SelfTargetMSIS, and
a key-only forger with `t` in full or a finder of the key, at the loss `l`. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C A α n M, Fits Q → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 510 * M ≤ 2 ^ 256 → let B := reduction Q C A
  forgery Q C A ≤ bound l Q.resharings α (toLattices .signing U.D U.R (signer Q) B) + Q.extra n M ∧
  forgery Q C A ≤ bound l Q.resharings α (toForgery .signing U.D U.R (signer Q) B + hashed n M / 2 ^ 512) + Q.extra n M
/-- **The four maps**, for `2^52` and `2^56` blocks. -/
def Maps : Prop := ∀ [U : Rules],
  (U.D ≠ .six → Secure (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Secure (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  (U.D = .six → Secure (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Secure (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩)
/-- At `2^22` resharings, `2^180` calls and moves and the order `2^12`: a factor `k`, a power `p`, the term `1.05 * 2^-E` of the ideal signer, and the added
terms, which stay below `2^-71` by `Block.Small` and make the floor of the bound. At the cap on calls the advantages lead (`Block/Range`). -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C A n M, Fits Q → Q.resharings ≤ 2 ^ 22 → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + M ≤ 2 ^ 180 → let B := reduction Q C A
  forgery Q C A ≤ k * (toLattices .signing U.D U.R (signer Q) B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + Q.extra n M ∧
  forgery Q C A ≤ k * (toForgery .signing U.D U.R (signer Q) B + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ E + Q.extra n M
/-- **In numbers.** -/
def Figure : Prop := ∀ [U : Rules], (U.D ≠ .six → InNumbers (2 ^ 60) 1.06 0.9991 130 ∧ InNumbers (2 ^ 64) 1.24 0.9982 131) ∧
  (U.D = .six → InNumbers (2 ^ 60) 1.09 0.999 128 ∧ InNumbers (2 ^ 64) 1.37 0.9976 130)
end Block.Sets
