import Gyre.Band.Links.Statement
import Gyre.Band.Engine.Main
import Gyre.Band.Corollary
import Gyre.Links.HashedMain
/-! # Wide masks on real links: the theorem -/
namespace Gyre.Band.Links.Main
open scoped BigOperators
open Common Gyre.Engine Gyre.Links Gyre.Band.Engine

set_option exponentiation.threshold 600 in
theorem unforgeable : Unforgeable := by
  intro p π _ _ enc enc₀ H E 𝒜 NG N Q a L hp he he₀ hc hQ ha hL W B S Q'
  obtain ⟨h1, hcnt⟩ := Hashed.Main.hashes p π enc enc₀ band H E 𝒜 NG N Q a hp he he₀ hc hQ
  have hQa : Q' + 3 * a ≤ 2 ^ 300 := by
    have hN : p.N + 1 ≤ 129 := by have := hp.1; omega
    have hm : Q' ≤ 129 * (2 ^ 250 + 2 * 2 ^ 250) := Nat.mul_le_mul hN (by omega)
    calc Q' + 3 * a ≤ 129 * (2 ^ 250 + 2 * 2 ^ 250) + 3 * 2 ^ 250 := by omega
      _ ≤ 2 ^ 300 := by norm_num
  obtain ⟨h2, hb⟩ := Gyre.Links.Main.anyCircuit good p π.bare enc₀ H E (Hashed.extractor enc 𝒜) NG N Q' (3 * a) hp he₀ hcnt hQa
  have h3 := Gyre.Band.Engine.Main.unforgeable p H E S NG N (Q' + p.N * (3 * a)) (3 * a) L hp hb hL
  have h4 := Gyre.Links.Main.provides p.N π p.C B
  have e : (((Q' + p.N * (3 * a) : ℕ) : ℝ) + (p.N : ℝ) * ((3 * a : ℕ) : ℝ)) * luck p = ((Q' : ℝ) + 6 * p.N * a) * luck p := by
    push_cast; ring
  simp only [] at h3
  linarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem uniformExpand : UniformExpand := by
  intro p π _ _ enc enc₀ H 𝒜 NG N Q a L hp he he₀ hc hQ ha hL B S Q'
  have hs : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho))) ≤ (N : ℝ) / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => Online.expect_seed (fun A => min 1 (N * (irregular A + 7 / 4 * Regularity.fine A))) rho,
      Finset.expect_const Finset.univ_nonempty]
    have h := Finset.expect_le_expect (s := Finset.univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * Regularity.fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one_div] at h'
    exact h.trans h'
  have h := Finset.expect_le_expect (s := Finset.univ) fun E _ =>
    unforgeable p (π E) (enc E) (enc₀ E) (H E) E (𝒜 E) NG N Q a L hp (he E) (he₀ E) (hc E) hQ ha hL
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg NG : (0 : ℝ) ≤ NG)
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at h ⊢
  rw [mul_add (NG : ℝ)] at h ⊢
  simp only [B, S, Q']
  linarith
end Gyre.Band.Links.Main
