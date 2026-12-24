import Gyre.Circuit.Main
import Gyre.Online.Corollary
/-! # The box game, for a uniform ExpandA and against the standard's own game -/
noncomputable section
namespace Gyre.Circuit
open Classical Common Common.Regularity
open Finset hiding image
open Gyre.Online (toStock toMlwe)
open scoped BigOperators

/-- For a uniform ExpandA the statistical loss is at most `N (2^-394 + 2^-299)` in the mean, plus `N L 2^-25600` in the strong game. The adversary may depend on
ExpandA. -/
def UniformExpand : Prop := ∀ (H : Bytes → Out) (N L : ℕ) (𝒜 : (Rho → Mat) → Adversary),
  (∀ E pk v, (𝒜 E pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (game H E false (𝒜 E))) ≤
    (𝔼 E, ((World.plain H E).euf65 true L (toStock _ L (toOnline H E (𝒜 E))) +
      ∑ i ∈ range N, (World.plain H E).mlwe65 (toMlwe _ false L (toOnline H E (𝒜 E)) i))) + N / 2 ^ 394 + N / 2 ^ 299 ∧
  (𝔼 E, (World.plain H E).Pr (game H E true (𝒜 E))) ≤
    (𝔼 E, ((World.plain H E).suf65 true L (toStock _ L (toOnline H E (𝒜 E))) +
      ∑ i ∈ range N, (World.plain H E).mlwe65 (toMlwe _ true L (toOnline H E (𝒜 E)) i))) + N / 2 ^ 394 + N / 2 ^ 299 +
      N * L / 2 ^ 25600
theorem uniformExpand : UniformExpand := fun H N L 𝒜 hN hL => by
  simp only [fun E strong => (Main.reduces H E strong (𝒜 E)).1]
  exact Online.uniformExpand H N L _ (fun E => (Main.reduces H E false (𝒜 E)).2 N (hN E)) hL

/-- Down to the game whose public key holds `t₁` alone, for every hash and ExpandA. The term `LowBits.atypical` is the share
of keys whose signer gives up, or signs with a zero challenge, on more than half of the messages that are `pre` and 64 more bytes, or whose matrix has
`L * 2^27 * fine A > 1`. Its size is a premise. -/
def FromHighBits : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (N L n : ℕ) (pre : Bytes) (S : LowBits.Solver) (𝒜 : Adversary),
  (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let W : World := .plain H E
  let B := toOnline H E 𝒜
  let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (E rho))) + N / 2 ^ 299
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game H E false 𝒜) ≤ W.euf65 false L (LowBits.reduce W pre S n (toStock W L B)) +
    ∑ i ∈ range N, W.mlwe65 (toMlwe W false L B i) + loss + low ∧
  W.Pr (game H E true 𝒜) ≤ W.suf65 false L (LowBits.reduce W pre S n (toStock W L B)) +
    ∑ i ∈ range N, W.mlwe65 (toMlwe W true L B i) + loss + N * L / 2 ^ 25600 + low
theorem fromHighBits : FromHighBits := fun H E N L n pre S 𝒜 hN hL =>
  have h := Online.fromHighBits H E N L n pre S _ ((Main.reduces H E false 𝒜).2 N hN) hL
  ⟨(Main.reduces H E false 𝒜).1.trans_le h.1, (Main.reduces H E true 𝒜).1.trans_le h.2⟩
end Gyre.Circuit
