import Gyre.Band.Main
import Gyre.Online.Corollary
/-! # Gyre with wide masks against the standard's own game, and for a uniform ExpandA

The first claim composes `Gyre.Band.unforgeable` with `Common.LowBits`: the stock forger learns `t₀` from signatures on random
messages and then runs Gyre's reduction. The added loss is the share of atypical keys (the signer gives up, or signs with a zero challenge, on more than
half of all messages, or `L 2^27 fine A > 1`; its size is a premise), the cone and a guess of a probed message. -/
noncomputable section
namespace Gyre.Band
open Classical Common Common.Regularity
open Finset hiding image
open scoped BigOperators

/-- Unforgeability in the game whose public key holds `t₁` alone, for every hash and ExpandA. -/
def FromHighBits : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L n : ℕ) (pre : Bytes) (S : LowBits.Solver)
    (B : Forger (.plain H expandA)), Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * (irregular (expandA rho) + 7 / 4 * fine (expandA rho)))) + N / 2 ^ 299
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game W false B) ≤ W.euf65 false L (LowBits.reduce W pre S n (toStock W L B)) + loss + low ∧
  W.Pr (game W true B) ≤ W.suf65 false L (LowBits.reduce W pre S n (toStock W L B)) + loss + N * L / 2 ^ 25600 + low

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

/-- For a uniform ExpandA, the whole loss is at most `N⋅(2^-199 + 2^-299)` in the mean, plus `N⋅L⋅2^-25600` in the strong game. The forger may depend on ExpandA. -/
def UniformExpand : Prop := ∀ (H : Bytes → Out) (N L : ℕ) (B : (E : Rho → Mat) → Forger (.plain H E)),
  (∀ E, Starts _ (B E) N) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (game _ false (B E))) ≤ (𝔼 E, (World.plain H E).euf65 true L (toStock _ L (B E))) +
    N / 2 ^ 199 + N / 2 ^ 299 ∧
  (𝔼 E, (World.plain H E).Pr (game _ true (B E))) ≤ (𝔼 E, (World.plain H E).suf65 true L (toStock _ L (B E))) +
    N / 2 ^ 199 + N / 2 ^ 299 + N * L / 2 ^ 25600

theorem min_mul_le (N : ℕ) {x : ℝ} : min 1 (N * x) ≤ N * min 1 x := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg N), mul_one]
    exact min_le_min_right _ (Nat.one_le_cast.2 h)

attribute [local irreducible] irregular fine in
theorem uniformExpand_of (small : Small) : UniformExpand := by
  intro H N L B hN hL
  have hs : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * fine (E rho))) ≤ N / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => Online.expect_seed (fun A => min 1 (N * (irregular A + 7 / 4 * fine A))) rho,
      Finset.expect_const univ_nonempty]
    have h := Finset.expect_le_expect (s := univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one_div] at h'
    exact h.trans h'
  have h1 := Finset.expect_le_expect (s := univ) fun E _ => (unforgeable H E N L (B E) (hN E) hL).1
  have h2 := Finset.expect_le_expect (s := univ) fun E _ => (unforgeable H E N L (B E) (hN E) hL).2
  simp only [Finset.expect_add_distrib, Fintype.expect_const] at h1 h2
  exact ⟨by linarith, by linarith⟩
theorem uniformExpand : UniformExpand := uniformExpand_of small
end Gyre.Band
