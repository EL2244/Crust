import Stateless.Steps.Statement.Game
import Common.LowBits.Statement
/-! # The ends of the bound: the standard's public key, and the small terms in numbers -/
noncomputable section
namespace Stateless.Held
open Classical Common Common.Regularity Stateless.Steps
open scoped BigOperators

/-- **The stock game with `t₁` alone.** `Steps.Unique65` ends at the strong game with all of `t` shown. After `r` more signatures on random
messages and a linear program (`Common.LowBits`), it ends at the game that shows the standard's public key. The share of atypical keys
is a premise on the hash and ExpandA, and the cone is small from about `r = 2^38`. The time of the linear program is not counted. -/
def StandardKey : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N c n L r : ℕ) (B : Forger P)
    (pre : Bytes) (S : LowBits.Solver), B.Within c n → 6 ≤ L →
  let W := World.plain H expandA
  let B' := Sessions.toListed H J (toSessions H J B)
  let T := Listed.toStock H expandA J N B' L
  W.Pr (game H expandA J N B) ≤ W.suf65 false L (LowBits.reduce W pre S r T) + (Listed.bound65 H expandA J N B' L - W.suf65 true L T) +
    (LowBits.atypical W pre Stock.key L + LowBits.cone r + r / 2 ^ 512) + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
set_option synthInstance.maxSize 2048 in
/-- **The small terms.** At the design's sizes, for up to `2^128` calls, `2^70` requests and `2^84` attempts and `L ≤ 2^64`, the terms of
`Steps.Unique65`, `UniqueLabels65`, `UniqueAll65`, `MasksOwn` and `LabelsOwn` beside the stock forger, MLWE and the matrix add up to at most
`2^-121`. The term for the matrix has a mean of at most `2^-310` over all functions in place of ExpandA. The terms of `Listed.bound65` are
written out here, and match it by reading. The other terms set the range of the bounds. Each attempt costs four MLWE terms and up
to one signature of the stock signer. So `2^64` stock signatures cover `2^64` attempts, and at 181 bits and `2^128` steps, by estimate,
the terms of ML-DSA-65's own MLWE instance pass 1 from `2^51` attempts. -/
def Figures : Prop :=
  (∀ (P : Setup) (N c n L : ℕ), Fintype.card P.F.E = 2 ^ 256 → P.blocks = 1536 → N ≤ 2 ^ 84 → c ≤ 2 ^ 128 → n ≤ 2 ^ 70 → L ≤ 2 ^ 64 →
    (N : ℝ) / 2 ^ 299 + N * L / 2 ^ 25600 + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n ≤ 1 / 2 ^ 121) ∧
  ∀ N : ℕ, N ≤ 2 ^ 84 → 𝔼 expandA : Rho → Mat, (N * 𝔼 rho, min 1 (7 / 4 * fine (expandA rho)) : ℝ) ≤ 1 / 2 ^ 310
end Stateless.Held
