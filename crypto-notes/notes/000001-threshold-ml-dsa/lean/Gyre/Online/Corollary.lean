import Gyre.Online.Main
import Common.LowBits.Main
/-! # Gyre's online game against the standard's own game, with `t₁` alone in the public key

Composes `Gyre.Online.unforgeable` with `Common.LowBits`: the stock forger learns `t₀` from signatures on random messages
and then runs Gyre's reduction. The added loss is the share of atypical keys (the signer gives up, or signs with a zero challenge, on more than
half of all messages, or `L 2^27 fine A > 1`; its size is a premise), the cone and a guess of a probed message. -/
noncomputable section
namespace Gyre.Online
open Classical Common Common.Regularity
open Finset hiding image
open scoped BigOperators

/-- Unforgeability in the game whose public key holds `t₁` alone, for every hash and ExpandA. -/
def FromHighBits : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L n : ℕ) (pre : Bytes) (S : LowBits.Solver)
    (B : Forger (.plain H expandA)), Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game W false B) ≤ W.euf65 false L (LowBits.reduce W pre S n (toStock W L B)) +
      ∑ τ ∈ range N, W.mlwe65 (toMlwe W false L B τ) + loss + low ∧
  W.Pr (game W true B) ≤ W.suf65 false L (LowBits.reduce W pre S n (toStock W L B)) +
      ∑ τ ∈ range N, W.mlwe65 (toMlwe W true L B τ) + loss + N * L / 2 ^ 25600 + low

theorem fromHighBits : FromHighBits := by
  intro H expandA N L n pre S B hN hL
  have hA := unforgeable H expandA N L B hN hL
  have hB := LowBits.Main.forTypicalKeys H expandA Stock.key L pre S n (toStock _ L B) fun s hs => Stock.key_short hs
  dsimp only at hA hB ⊢
  exact ⟨by linarith [hA.1, hB.1], by linarith [hA.2, hB.2]⟩

/-- The reduction asks at most `n` more signatures than one for each attempt. -/
def AsksHigh : Prop := ∀ (W : World) (L N n : ℕ) (pre : Bytes) (S : LowBits.Solver) (B : Forger W), Starts W B N →
  ∀ pk, (LowBits.reduce W pre S n (toStock W L B) pk).Calls Sum.isRight (N + n)

theorem asksHigh : AsksHigh := fun W L N n pre S B hN pk =>
  LowBits.Main.asks W pre S n (toStock W L B) N (fun k => asksOnce W L N B hN k) pk
set_option maxRecDepth 100000 in
/-- A mean over a uniform ExpandA reads each seed's matrix as a uniform matrix. -/
theorem expect_seed (g : Mat → ℝ) (rho : Rho) : 𝔼 E : Rho → Mat, g (E rho) = 𝔼 A : Mat, g A := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt rho Mat) (fun E => g (E rho)) (fun p => g p.1) fun E => rfl,
    ← univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun A _ => Finset.expect_const univ_nonempty (g A)

/-- For a uniform ExpandA, the statistical term is at most `N⋅2^-394` in the mean. The forger may depend on ExpandA. -/
def UniformExpand : Prop := ∀ (H : Bytes → Out) (N L : ℕ) (B : (E : Rho → Mat) → Forger (.plain H E)),
  (∀ E, Starts _ (B E) N) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (game _ false (B E))) ≤ (𝔼 E, ((World.plain H E).euf65 true L (toStock _ L (B E)) +
      ∑ τ ∈ range N, (World.plain H E).mlwe65 (toMlwe _ false L (B E) τ))) + N / 2 ^ 394 + N / 2 ^ 299 ∧
  (𝔼 E, (World.plain H E).Pr (game _ true (B E))) ≤ (𝔼 E, ((World.plain H E).suf65 true L (toStock _ L (B E)) +
      ∑ τ ∈ range N, (World.plain H E).mlwe65 (toMlwe _ true L (B E) τ))) + N / 2 ^ 394 + N / 2 ^ 299 + N * L / 2 ^ 25600

theorem uniformExpand : UniformExpand := by
  intro H N L B hN hL
  have hs : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (7 / 4 * fine (E rho)) ≤ 1 / 2 ^ 394 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => expect_seed (fun A => min 1 (7 / 4 * fine A)) rho, Finset.expect_const univ_nonempty]
    exact small
  have h1 := Finset.expect_le_expect (s := univ) fun E _ => (unforgeable H E N L (B E) (hN E) hL).1
  have h2 := Finset.expect_le_expect (s := univ) fun E _ => (unforgeable H E N L (B E) (hN E) hL).2
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at h1 h2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hs hN0
  simp only [Finset.expect_add_distrib]
  constructor
  · have : (N : ℝ) * (1 / 2 ^ 394) = N / 2 ^ 394 := by ring
    linarith
  · have : (N : ℝ) * (1 / 2 ^ 394) = N / 2 ^ 394 := by ring
    linarith
end Gyre.Online
