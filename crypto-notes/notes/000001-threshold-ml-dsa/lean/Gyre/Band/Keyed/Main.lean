import Gyre.Band.Keyed.Statement
import Gyre.Band.Engine.Main
import Gyre.Band.Corollary
import Gyre.Keyed.TypedMain
import Common.LowBits.Main
/-! # Wide masks on the party with typed inputs: the theorem -/
namespace Gyre.Band.Keyed.Main
open scoped BigOperators
open Common Gyre.Engine Gyre.Keyed Gyre.Band.Engine

set_option exponentiation.threshold 600 in
theorem unforgeable : Unforgeable := by
  intro p π _ _ enc enc₀ mat H E 𝒜 NG N Q a L ⟨hp, hT, hr, he, he₀, hc, hQ, ha⟩ hL W B S
  let Q' := (p.N + 1) * (Q + 3 * a); let a' := (p.N + 3) * a
  obtain ⟨h1, hcnt⟩ := Typed.Main.reads good p π enc enc₀ mat H E 𝒜 NG N Q a hp he he₀ hc hQ
  have hQa : Q' + a' ≤ 2 ^ 300 := by
    have hN := hp.1
    have h₁ : Q' ≤ 129 * (2 ^ 250 + 3 * 2 ^ 250) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : a' ≤ 131 * 2 ^ 250 := Nat.mul_le_mul (by omega) ha
    exact (Nat.add_le_add h₁ h₂).trans (by norm_num)
  obtain ⟨h2, hb⟩ := Gyre.Keyed.Main.hides good p π.bare enc₀ H E (Typed.extractor enc mat band H E 𝒜) NG N Q' a' hp hT hr he₀ hcnt hQa
  have h3 := Gyre.Band.Engine.Main.unforgeable p H E S NG N (Q' + p.N * a') a' L hp hb hL
  have h4 := Gyre.Keyed.Main.provides p.N π p.C B
  have e : (((Q' + p.N * a' : ℕ) : ℝ) + (p.N : ℝ) * (a' : ℝ)) * luck p = ((Q' : ℝ) + 2 * p.N * a') * luck p := by
    push_cast; ring
  refine ⟨?_, fun g => Gyre.Band.asksOnce' _ L N _ ((Gyre.Band.Engine.Main.realizes p H E _ 0 N _ _ hp hb).2 g)⟩
  dsimp only [primitives, oracle] at h3 ⊢
  linarith
theorem fromHighBits : FromHighBits := by
  intro p π _ _ enc enc₀ mat H E 𝒜 NG N Q a L n pre R fair hL W B S
  obtain ⟨h, c⟩ := unforgeable p π enc enc₀ mat H E 𝒜 NG N Q a L fair hL
  refine ⟨?_, fun g => LowBits.Main.asks W pre R n _ N (c g)⟩
  have hs := Finset.sum_le_sum (s := Finset.range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (toStock W L (toBand H E g N S)) fun s hs => Stock.key_short hs).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp only [World.euf65] at h ⊢
  linarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem uniformExpand : UniformExpand := by
  intro Ω _ _ E hE p π _ _ enc enc₀ mat H 𝒜 NG N Q a L fair hL B S
  have hs : 𝔼 ω, 𝔼 rho, min 1 (N * (irregular (E ω rho) + 7 / 4 * Regularity.fine (E ω rho))) ≤ (N : ℝ) / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => hE (fun A => min 1 (N * (irregular A + 7 / 4 * Regularity.fine A))) rho,
      Finset.expect_const Finset.univ_nonempty]
    have h := Finset.expect_le_expect (s := Finset.univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * Regularity.fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one_div] at h'
    exact h.trans h'
  have h := Finset.expect_le_expect (s := Finset.univ) fun ω _ =>
    (unforgeable p (π ω) enc (enc₀ ω) (mat ω) (H ω) (E ω) (𝒜 ω) NG N Q a L (fair ω) hL).1
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg NG : (0 : ℝ) ≤ NG)
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at h ⊢
  rw [mul_add (NG : ℝ)] at h ⊢
  simp only [B, S]
  linarith
end Gyre.Band.Keyed.Main
