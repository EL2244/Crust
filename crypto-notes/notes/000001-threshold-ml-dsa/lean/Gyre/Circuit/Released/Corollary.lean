import Gyre.Circuit.Released.Main
import Gyre.Online.Released.Corollary
/-! # The box game that counts finished attempts, for a uniform ExpandA and for the key with `t₁` alone -/
noncomputable section
namespace Gyre.Circuit.Released
open Classical Common Common.Regularity
open Finset hiding image
open Gyre.Online (toStock toMlwe)
open Gyre.Online.Released (toSearch)
open scoped BigOperators

/-- For a uniform ExpandA the term in `fine` is at most `N 2^-394` in the mean. The adversary may depend on ExpandA. -/
def UniformExpand : Prop := ∀ (H : Bytes → Out) (N L : ℕ) (𝒜 : (Rho → Mat) → Adversary),
  (∀ E pk v, (𝒜 E pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let B E := toReleased H E (𝒜 E)
  let B' E := Online.Released.toOnline _ (B E)
  (𝔼 E, (World.plain H E).Pr (game H E (𝒜 E))) ≤
    (𝔼 E, ((World.plain H E).suf65 true L (toStock _ L (B' E)) + ∑ i ∈ range N, (World.plain H E).mlwe65 (toMlwe _ true L (B' E) i))) +
    N / 2 ^ 394 + N / 2 ^ 299 + N * L / 2 ^ 25600 +
    (𝔼 E, ∑ i ∈ range N, (World.plain H E).mlwe65 (toSearch _ (B E) i)) + N / 2 ^ 13000
set_option maxRecDepth 100000 in
theorem uniformExpand : UniformExpand := fun H N L 𝒜 hN hL => by
  have h1 E := Online.Released.reduces H E N _ ((reduces H E (𝒜 E)).2 N (hN E))
  have h2 := (Online.uniformExpand H N L (fun E => Online.Released.toOnline _ (toReleased H E (𝒜 E))) (fun E => (h1 E).2) hL).2
  have h3 := Finset.expect_le_expect (s := univ) fun E _ => (reduces H E (𝒜 E)).1.trans (h1 E).1
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const] at h3
  exact h3.trans (add_le_add_left (add_le_add_left h2 _) _)

/-- Down to the game whose public key holds `t₁` alone, still on ideal draws and with a cap of `L` passes (`L ≥ 814` is the instance
to quote). The reduction first asks for `n` signatures and finds `t₀` with the solver `S` of a linear program, so it makes `N + n`
calls. It adds `LowBits.atypical`, whose size is a premise for fixed functions, `n 2^-512` and `LowBits.cone n`, which is above 1
for small `n` and at most `2^-256` at `n = 2^38`. -/
def FromHighBits : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (N L n : ℕ) (pre : Bytes) (S : LowBits.Solver) (𝒜 : Adversary),
  (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let W : World := .plain H E
  let B := toReleased H E 𝒜
  let F := LowBits.reduce W pre S n (toStock W L (Online.Released.toOnline W B))
  let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game H E 𝒜) ≤ W.suf65 false L F +
    ∑ i ∈ range N, (W.mlwe65 (toMlwe W true L (Online.Released.toOnline W B) i) + W.mlwe65 (toSearch W B i)) + loss + low ∧
  ∀ pk, (F pk).Calls Sum.isRight (N + n)
theorem fromHighBits : FromHighBits := fun H E N L n pre S 𝒜 hN hL =>
  have h := Online.Released.fromHighBits H E N L n pre S _ ((reduces H E 𝒜).2 N hN) hL
  ⟨(reduces H E 𝒜).1.trans h.1, h.2⟩
end Gyre.Circuit.Released
