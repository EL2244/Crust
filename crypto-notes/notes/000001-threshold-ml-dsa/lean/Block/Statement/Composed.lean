import Block.Statement.Claims
import Block.Statement.Counts
import Block.Statement.Wide
/-! # Blocks over ideal preprocessing, a trusted coin and ideal channels, down to ML-DSA-65's own problems

This joins the step to the ideal signer with a bound on the ideal signer. `Composes` holds for each kit and takes that bound as a
premise. `Lines` and `WideLines` have no premise left. For the Rényi order `a` of the nonce's rejection theorem, the solvers' advantage
enters at the power `((a - 1)/a)(1 - 1/α)`, and `Small` bounds the terms that the step to the ideal signer adds. The adversary is classical. It makes `n` calls of the
oracles and `M` other moves, and the reduction around it makes `n + 462 M` calls and sends `48 M` messages. The solvers are those of
`MoulinTracked.Signer`, run around that reduction. What is ideal and what is left out is listed in `Scheme`, `Prep` and `MoulinTracked.Signer.Statement`,
whose game is here played on lines by the scheme with blocks.

The caps of `2^60` and `2^64` attempts allow `2^52.1` and `2^56.1` coins, where `proofs/block-sessions.md` has rows at `2^52` and `2^56` blocks.
Two parameter sets under one key, the centred pick and the late game are in `Block/Signer`, for the ideal signer, and `Block/Sets` has these claims at key set 4. The coin is trusted here, so the bounds hold no term for its toss, and they
hold none for the engine, whose terms are the larger part of the bound in section 6 of that file. Both endings stop short of the standard's own game, which
`Quantum` reaches through forgers that ask for about `2^38` signatures.

`Tossed`, `Wire`, `Quantum` and `ManyKeys` each vary these claims in one respect (the toss of the coin, real messages, quantum calls,
many tries of key generation, where these claims have one). `ManyQuantum` joins the last two, and no other claim joins two of them.
These claims of `MoulinUnaided` are not carried over: lists of attempts, the sampler of wide masks, strong unforgeability and
adaptive corruption. `Block/Late` counts messages from round 4, and `Block/Joined` joins the claims of this file with the engine. -/
noncomputable section
namespace Block
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)

/-- The calls of `H` that the games on collisions count: those of the reduction, and 64 for each of its messages. -/
def hashed (n M : ℕ) : ℝ := n + 462 * M + 64 * (48 * M + 2)
/-- The chance that two messages have one `μ`, and `P^-3` for each value named in a check, each load and each attempt. -/
def Caps.extra (Q : Caps) (n M : ℕ) : ℝ := hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 + Q.checks
variable [kit : Kit] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
/-- The caller of the ideal signer that the two steps make of `A`. -/
def reduction : MoulinTracked.Signer.Adversary := Core.simulator Q (toCore Q C A)
/-- An order up to `2^16`, and the adversary's calls and moves. -/
def Within (α : ℝ) (n M : ℕ) : Prop := Q.names = 1 ∧ 1 < α ∧ α ≤ 2 ^ 16 ∧
  (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M ∧ n + 510 * M ≤ 2 ^ 256
/-- **A forger against the scheme** gives solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a
key-only forger against ML-DSA-65 with `t` in full or a finder of its key, at the loss `l` of the nonce's rejection theorem. The term
`hashed n M / 2^512` pays for a message whose `μ` equals `H(pk)`. -/
def Bounded (l : Loss) (α : ℝ) (n M : ℕ) : Prop :=
  forgery Q C A ≤ bound l Q.resharings α (toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ bound l Q.resharings α (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
/-- The claim when the drawn blocks hold at most `N` attempts in all, made or not, and at most `2^60` attempts are requested. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C A α n M, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Within Q A α n M → Bounded Q C A l α n M
/-- **Any kit**, given a bound on its ideal signer under the caps `cap`. -/
def Composes : Prop := ∀ [Kit] cap (l : IdealSigner.Caps → Loss), Holds cap l →
  ∀ Q C A α n M, cap Q.signer → Within Q A α n M → Bounded Q C A (l Q.signer) α n M
/-- **Blocks of 238 attempts on lines in 18 directions, at the scales 5 and 20**, the set for up to 40 signers (key set 5). -/
def Lines : Prop := letI := lines18
  Secure (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Secure (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩
/-- **The same at the scales 6 and 24**, the set for up to 128 signers (key set 6). -/
def WideLines : Prop := letI := wide18
  Secure (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Secure (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- **The added terms.** At `2^22` resharings, blocks of 238 that hold `2^64` attempts, `2^60` requested attempts, and `2^180` calls and
moves, they stay below `2^-71`. The covers of the attempts make up most of this, at about `2^-131.7` each. -/
def Small : Prop := ∀ (Q : Caps) n M, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → 238 * Q.blocks ≤ 2 ^ 64 → Q.attempts ≤ 2 ^ 60 →
  n + M ≤ 2 ^ 180 → Q.extra n M ≤ 1 / 2 ^ 71
/-- At `2^22` resharings, `2^180` calls and moves and the order `2^12`: a factor `k`, a power `p`, the floor `1.05 * 2^-E` of the ideal signer and
the terms of `Small`. The bound of `proofs/block-sessions.md` charges share conversion less, so its figures are a little better. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C A n M, Q.resharings ≤ 2 ^ 22 → kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  Within Q A 4096 n M → n + M ≤ 2 ^ 180 →
  forgery Q C A ≤ k * (toLattices Q.signer (reduction Q C A) + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + Q.extra n M ∧
  forgery Q C A ≤ k * (toForgery Q.signer (reduction Q C A) + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ E + Q.extra n M
/-- **In numbers**, at both sets and both caps. -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130
end Block
