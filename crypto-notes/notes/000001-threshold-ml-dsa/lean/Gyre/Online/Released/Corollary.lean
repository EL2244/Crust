import Gyre.Online.Released.Main
import Gyre.Online.Corollary
/-! # Released signatures, against the standard's own game with `t₁` alone in the public key -/
noncomputable section
namespace Gyre.Online.Released
open Classical Common Common.Regularity
open Finset hiding image
open scoped BigOperators

/-- The bound against the game whose public key holds `t₁` alone. It adds three terms: `LowBits.atypical`, the share of keys
whose signer gives up, or signs with a zero challenge, on more than half of the messages that are `pre` and 64 more bytes, or whose matrix is irregular, whose size is a premise for fixed
functions; `LowBits.cone n`; and `n 2^-512`. The reduction asks for at most `N + n` signatures. -/
def FromHighBits : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L n : ℕ) (pre : Bytes) (S : LowBits.Solver)
    (B : Forger (.plain H expandA)), Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let F := LowBits.reduce W pre S n (toStock W L (toOnline W B))
  let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game W B) ≤ W.suf65 false L F +
    ∑ τ ∈ range N, (W.mlwe65 (toMlwe W true L (toOnline W B) τ) + W.mlwe65 (toSearch W B τ)) + loss + low ∧
  ∀ pk, (F pk).Calls Sum.isRight (N + n)
theorem fromHighBits : FromHighBits := by
  intro H expandA N L n pre S B hN hL
  have h1 := reduces H expandA N B hN
  have h2 := (Online.fromHighBits H expandA N L n pre S _ h1.2 hL).2
  refine ⟨?_, asksHigh _ L N n pre S _ h1.2⟩
  dsimp only at h1 h2 ⊢
  rw [sum_add_distrib]
  have key {g o s x y a b c e l : ℝ} (h : g ≤ o + y + e) (h' : o ≤ s + x + (a + b) + c + l) :
      g ≤ s + (x + y) + (a + b + c + e) + l := by linarith
  exact key h1.1 h2
end Gyre.Online.Released
