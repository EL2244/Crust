import Block.Engine.Proof.EndJoin
import Moulin.Proof.Engine.EndSum
open Common
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (End.PrM_mem End.two_rpow_ge End.unroll)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.End
open Classical Finset
open scoped ENNReal

theorem rate : (2 : ℝ) ^ (-73.85 : ℝ) + 2 * (2 ^ (-94 : ℝ) + 2 ^ (-83 : ℝ)) ≤ 2 ^ (-73.8 : ℝ) := by
  have e (x y : ℝ) : (2 : ℝ) ^ (x + y) = 2 ^ x * 2 ^ y := Real.rpow_add two_pos x y
  have h1 := two_rpow_ge (y := 0.05) (by norm_num)
  have h2 := two_rpow_ge (y := 0.15) (by norm_num)
  have e1 : (2 : ℝ) ^ (-73.8 : ℝ) = 2 ^ (-73.85 : ℝ) * 2 ^ (0.05 : ℝ) := by rw [← e]; norm_num
  have e2 : (2 : ℝ) ^ (-73.85 : ℝ) = 2 ^ (-74 : ℝ) * 2 ^ (0.15 : ℝ) := by rw [← e]; norm_num
  have e3 : (2 : ℝ) ^ (-74 : ℝ) = 1 / 2 ^ 74 ∧ (2 : ℝ) ^ (-83 : ℝ) = 1 / 2 ^ 83 ∧ (2 : ℝ) ^ (-94 : ℝ) = 1 / 2 ^ 94 := by
    simp only [Real.rpow_neg zero_le_two, one_div]; norm_num
  have h4 : 1 / 2 ^ 74 * (1 + 0.6931 * 0.15) ≤ (2 : ℝ) ^ (-73.85 : ℝ) := by rw [e2, e3.1]; gcongr
  have h5 : (2 : ℝ) ^ (-73.85 : ℝ) * (1 + 0.6931 * 0.05) ≤ 2 ^ (-73.8 : ℝ) := by rw [e1]; gcongr
  rw [e3.2.1, e3.2.2]
  norm_num at h4 h5 ⊢; linarith
theorem whole (h1 : Plants) (h2 : Stops) (h3 : Draws) (h4 : Splits) (h5 : Isolates) (h6 : Covers) (h7 : Forms)
    (h8 : Tails) (h9 : Hops) (h10 : Redraws) (h11 : Ends) : Whole := by
  intro G F α H ρ 𝒜 U event hs
  set g : ℕ → ℝ := fun i => gameAt H ρ 𝒜 U event i none false
  set T : ℕ → ℝ := fun i => hops H ρ 𝒜 U event i false + hops H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  have hK : 1 ≤ twice ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (ex _) (ex _))
  have hT (i) : 0 ≤ T i := add_nonneg (add_nonneg (hops_nonneg ..) (hops_nonneg ..)) (by positivity)
  have step (i) : g i ≤ Real.exp (2 ^ (-73.85 : ℝ)) * twice ^ 2 * (g (i + 1) + T i) := by
    refine (h3 G F α H ρ 𝒜 U event hs i).trans ?_
    rw [mul_assoc]; gcongr
    obtain ⟨a, b⟩ := h4 G F α H ρ 𝒜 U event hs i
    have c := one_run (𝒜 := 𝒜) h5 h6 h7 h8 h9 h10 hs i
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hK)]
  have hr : (Real.exp (2 ^ (-73.85 : ℝ)) * twice ^ 2) ^ ρ.nb ≤ factor ρ.nb := by
    rw [twice, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, factor]
    gcongr; exact rate
  have hS := sum_nonneg (s := range ρ.nb) fun i _ => hT i
  have chain : g 0 ≤ factor ρ.nb * (g ρ.nb + ∑ i ∈ range ρ.nb, T i) :=
    (unroll (one_le_mul_of_one_le_of_one_le (ex _) hK) hT step ρ.nb).trans
      (mul_le_mul_of_nonneg_right hr (add_nonneg (PrM_mem ..).1 hS))
  have hide_eq : hide ρ 𝒜 U event H = ∑ i ∈ range ρ.nb, T i + ρ.nb * (2 * 2 ^ (-139 : ℝ)) := by
    have : (2 : ℝ) ^ (-135 : ℝ) = 16 * 2 ^ (-139 : ℝ) := by
      rw [show (-135 : ℝ) = 4 + -139 by norm_num, Real.rpow_add two_pos]; norm_num
    simp only [hide, T, Fintype.sum_bool, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hops, this]; ring
  have hR : 0 < factor ρ.nb := Real.exp_pos _
  unfold bound plantTerm
  have a := h1 G F α H ρ 𝒜 U event hs
  have b := h2 G F α H ρ 𝒜 U event hs
  have c : g ρ.nb = boxedAt H ρ 𝒜 U event := h11 G F α H ρ 𝒜 U event hs
  have e : (G.n : ℝ) / 2 ^ 294 = 2 * (G.n / 2 ^ 295) := by rw [show (295 : ℕ) = 294 + 1 from rfl, pow_succ]; field_simp
  have f : 0 ≤ factor ρ.nb * (ρ.nb * (2 * 2 ^ (-139 : ℝ))) :=
    mul_nonneg hR.le (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have y0 : (0 : ℝ) ≤ G.n / 2 ^ 295 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  rw [hide_eq, e]; rw [c] at chain
  simp only [g] at chain
  beta_reduce at a b
  generalize (G.n : ℝ) / 2 ^ 295 = y, (ρ.nb : ℝ) * (2 * 2 ^ (-139 : ℝ)) = u at b f y0 ⊢
  linarith
end MoulinBlock.Engine.End
