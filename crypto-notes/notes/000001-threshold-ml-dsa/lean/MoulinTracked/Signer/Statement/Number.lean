import MoulinTracked.Signer.Statement
/-! # The ideal signer's bound as a number

`Figure` bounds a win by a power of the sum `Y` of two advantages. `OneBit` reads it from right to left: `Y` is at least half of a win above `2^-118`. One adversary
fixes the challenge, `z = 0` and the hints, and varies the message, as under a stock key. So no price of `Y` for all adversaries of a size lies under half
the chance of this search among the challenges, which is an estimate outside Lean. -/
noncomputable section
namespace MoulinTracked.Signer.Number
open Common Moulin Finset
open IdealSigner (Output)

/-- At the counts of `InNumbers` a win on `μ` is at most the larger of `2 Y` and `2^-118`. For at most `2^128` calls in all, a win on a message adds `2^-125`. -/
def AtMostTwice [Kit] (N : ℕ) : Prop := ∀ C (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, Within N C →
  C.resharings ≤ 2 ^ 22 → A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 →
  ∀ Y ∈ [toForgery C A.shadow, toLattices C A.shadow], (game C .mu).chance A.shadow ≤ 2 * max Y (1 / 2 ^ 119) ∧
    (n + h + 64 * (M + 2) ≤ 2 ^ 128 → (game C .message).chance A.shadow ≤ 2 * max Y (1 / 2 ^ 119) + 1 / 2 ^ 125)
/-- **The signer costs one bit at most** against the sum `Y`, at all four rows on lines, down to `Y = 2^-119`. -/
def OneBit : Prop := (@AtMostTwice lines18 (2 ^ 60) ∧ @AtMostTwice lines18 (2 ^ 64)) ∧
  @AtMostTwice lines35 (2 ^ 60) ∧ @AtMostTwice lines35 (2 ^ 64)

/-- Arithmetic on the search among the challenges, which bounds no `Y`. **Where it leaves room.** For attacks that fix one challenge for each `w₁` ahead, at one call for each call and with `2^128`
classical calls, the rule on searches gives `2^-63` at most for `d n ≤ 2^160`, and `2^-31` for `d n ≤ 2^192`, as at `2^128` calls in `2^64` layers.
**Where it leaves none.** A try takes three calls. Grover's search with six calls in six layers for a round succeeds with chance about `d n / (9 #Ball)`, by estimate.
This passes 1 at `2^115` calls at full depth and at `2^179` calls in `2^50` layers, both inside the caps of `InNumbers`. A classical search
reaches about `n / (3 #Ball)`, between `2^-47` and `2^-46` at `2^180` calls and over 1 at `2^227`. Both lie above the largest added term of `Figure` from `d n = 2^101` and `n = 2^100` on. -/
def Searched : Prop :=
  (∀ n d h m : ℕ, h + m ≤ 2 ^ 128 → let price := (Gains.quantum n d h).search 1 m (1 / #Ball)
    (d * n ≤ 2 ^ 160 → price ≤ 1 / 2 ^ 63) ∧ (d * n ≤ 2 ^ 192 → price ≤ 1 / 2 ^ 31)) ∧
  let grover (n d : ℕ) : ℝ := d * n / (9 * #Ball); let tries (n : ℕ) : ℝ := n / (3 * #Ball)
  1 < grover (2 ^ 115) (2 ^ 115) ∧ 1 < grover (2 ^ 179) (2 ^ 50) ∧ 1 / 2 ^ 47 < tries (2 ^ 180) ∧ tries (2 ^ 180) < 1 / 2 ^ 46 ∧
    1 < tries (2 ^ 227) ∧ 1.05 / 2 ^ 128 < grover (2 ^ 51) (2 ^ 50) ∧ 1.05 / 2 ^ 128 < tries (2 ^ 100)

/-- **The term for two messages with one `μ`**, for `m = 64 (M + 2)` and `N` calls in all, is at most `8 N^3 / 2^512` for quantum adversaries and `N^2 / 2^513` for classical
ones. Control: inside the range of `Holds` the quantum term passes 1 at `2^170` calls at full depth, at `2^170` classical calls beside one quantum call and at `2^165`
messages, and the classical term passes 1 at `2^251` messages. -/
def Collides : Prop :=
  let quantum (n d h M : ℕ) := (Gains.quantum n d h).collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
  let counted (n M : ℕ) := (Gains.counted n).collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
  (∀ n d h M N : ℕ, d ≤ n → n + h + 64 * (M + 2) ≤ N → quantum n d h M ≤ 8 * N ^ 3 / 2 ^ 512) ∧
  (∀ n M N : ℕ, n + 64 * (M + 2) ≤ N → counted n M ≤ N ^ 2 / 2 ^ 513) ∧
  1 < quantum (2 ^ 170) (2 ^ 170) 0 0 ∧ 1 < quantum 1 1 (2 ^ 170) 0 ∧ 1 < quantum 1 1 0 (2 ^ 165) ∧ 1 < counted 0 (2 ^ 251)
end MoulinTracked.Signer.Number
