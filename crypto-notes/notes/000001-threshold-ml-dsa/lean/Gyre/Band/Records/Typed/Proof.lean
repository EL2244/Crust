import Gyre.Band.Records.Typed.Statement
import Gyre.Band.Reshare.Main
import Gyre.Band.Corollary
import Gyre.Records.Proof.TypedTop
import Common.LowBits.Main
/-! # Wide masks on the party with typed inputs and resharing: the steps -/
namespace Gyre.Band.Records.Typed
open scoped BigOperators
open Common Gyre.Records Gyre.Records.Typed
open Gyre.Reshare (luck)
open Gyre.Band.Engine (band)
open Gyre.Band.Reshare (toBand)

/-- The ideal service, then the extractor, then the simulator, then the engine with wide masks. -/
theorem unforgeable_of (hP : Provides) (hR : Reads band) (hS : Hides band) : Unforgeable := by
  intro p π _ _ _ enc enc₀ mat H E 𝒜 NG N Q a L fair hL W B S
  let Q' := (p.T + 1) * (Q + 3 * a); let a' := p.N + 5 * a
  have hQa : Q' + a' ≤ 2 ^ 300 := fair.small
  obtain ⟨hN, hr, hs, -, hk, hv, hp, he, he₀, hc, hQ, -, ht⟩ := fair
  obtain ⟨h1, hcnt⟩ := hR p π enc enc₀ mat H E 𝒜 NG N Q a hp hv he he₀ hc hQ
  obtain ⟨h2, hb⟩ := hS p π.bare enc₀ H E (extractor enc mat band H E 𝒜) NG N Q' a' ⟨hN, hr, hs, hk, he₀, hcnt, hQa, ht⟩
  have h3 := Gyre.Band.Reshare.Main.unforgeable p H E S NG N (Q' + p.N * a') a' L hb hL
  have h4 := hP p.N π p.C B
  have e : (((Q' + p.N * a' : ℕ) : ℝ) + (p.T : ℝ) * (a' : ℝ)) * luck p = ((Q' : ℝ) + (p.N + p.T) * a') * luck p := by
    push_cast; ring
  refine ⟨?_, fun g => Gyre.Band.asksOnce' _ L N _ ((Gyre.Band.Reshare.Main.realizes p H E _ 0 N _ _ hb).2 g)⟩
  dsimp only [linkTerms, oracle] at h3 ⊢
  linarith
theorem fromHighBits_of (hU : Unforgeable) : FromHighBits := by
  intro p π _ _ _ enc enc₀ mat H E 𝒜 NG N Q a L n pre R fair hL W B S
  obtain ⟨h, c⟩ := hU p π enc enc₀ mat H E 𝒜 NG N Q a L fair hL
  refine ⟨?_, fun g => LowBits.Main.asks W pre R n _ N (c g)⟩
  have hs := Finset.sum_le_sum (s := Finset.range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (toStock W L (toBand H E g N S)) fun s hs => Stock.key_short hs).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp only [World.euf65] at h ⊢
  linarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem mean_small {Ω : Type} [Fintype Ω] [Nonempty Ω] {E : Ω → Rho → Mat} (hE : ∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) (NG N : ℕ) :
    NG * 𝔼 ω, 𝔼 rho, min 1 (N * (irregular (E ω rho) + 7 / 4 * Regularity.fine (E ω rho))) ≤ NG * ((N : ℝ) / 2 ^ 199) := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg NG)
  rw [Finset.expect_comm]
  rw [Finset.expect_congr rfl fun rho _ => hE (fun A => min 1 (N * (irregular A + 7 / 4 * Regularity.fine A))) rho,
    Finset.expect_const Finset.univ_nonempty]
  have h := Finset.expect_le_expect (s := Finset.univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * Regularity.fine A)
  rw [← Finset.mul_expect] at h
  have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [mul_one_div] at h'
  exact h.trans h'
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem uniformExpand_of (hU : Unforgeable) : UniformExpand := by
  intro Ω _ _ E hE p π _ _ _ enc enc₀ mat H 𝒜 NG N Q a L fair hL B S
  have h := Finset.expect_le_expect (s := Finset.univ) fun ω _ =>
    (hU p (π ω) enc (enc₀ ω) (mat ω) (H ω) (E ω) (𝒜 ω) NG N Q a L (fair ω) hL).1
  have hs := mean_small hE NG N
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at h ⊢
  rw [mul_add (NG : ℝ)] at h ⊢
  simp only [B, S]
  linarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem uniformHighBits_of (hU : FromHighBits) : UniformHighBits := by
  intro Ω _ _ E hE p π _ _ _ enc enc₀ mat H 𝒜 NG N Q a L n pre R fair hL W B S
  have h := Finset.expect_le_expect (s := Finset.univ) fun ω _ =>
    (hU p (π ω) enc (enc₀ ω) (mat ω) (H ω) (E ω) (𝒜 ω) NG N Q a L n pre R (fair ω) hL).1
  have hs := mean_small hE NG N
  simp only [mul_add (NG : ℝ), Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at h ⊢
  simp only [W, B, S]
  linarith
end Gyre.Band.Records.Typed
