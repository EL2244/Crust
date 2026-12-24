import Moulin.Proof.Engine.EndSum
import MoulinUnaided.Carries.Proof.Engine.EndJoin
open Common
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal

theorem wholeC (h1 : PlantsC) (h2 : StopsC) (h3 : DrawsC) (h4 : SplitsC) (h5 : IsolatesC) (h6 : CoversC) (h7 : FormsC)
    (h8 : Tails) (h9 : HopsC) (h10 : RedrawsC) (h11 : EndsC) : WholeC := by
  intro G F α H ρ 𝒜 U event hs
  set g : ℕ → ℝ := fun i => gameAtC H ρ 𝒜 U event i none false
  set T : ℕ → ℝ := fun i => hopsC H ρ 𝒜 U event i false + hopsC H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  have hK : 1 ≤ twice ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (ex _) (ex _))
  have hT (i) : 0 ≤ T i := add_nonneg (add_nonneg (hops_nonnegC ..) (hops_nonnegC ..)) (by positivity)
  have step (i) : g i ≤ Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2 * (g (i + 1) + T i) := by
    refine (h3 G F α H ρ 𝒜 U event hs i).trans ?_
    rw [mul_assoc]; gcongr
    obtain ⟨a, b⟩ := h4 G F α H ρ 𝒜 U event hs i
    have c := one_runC (𝒜 := 𝒜) h5 h6 h7 h8 h9 h10 hs i
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hK)]
  have hr : (Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2) ^ ρ.nb ≤ factor ρ.nb := by
    rw [twice, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, factor]
    gcongr; exact rate
  have hS := sum_nonneg (s := range ρ.nb) fun i _ => hT i
  have chain : g 0 ≤ factor ρ.nb * (g ρ.nb + ∑ i ∈ range ρ.nb, T i) :=
    (unroll (one_le_mul_of_one_le_of_one_le (ex _) hK) hT step ρ.nb).trans
      (mul_le_mul_of_nonneg_right hr (add_nonneg (PrM_mem ..).1 hS))
  have hide_eq : hideC ρ 𝒜 U event H = ∑ i ∈ range ρ.nb, T i + ρ.nb * (2 * 2 ^ (-139 : ℝ)) := by
    have : (2 : ℝ) ^ (-135 : ℝ) = 16 * 2 ^ (-139 : ℝ) := by
      rw [show (-135 : ℝ) = 4 + -139 by norm_num, Real.rpow_add two_pos]; norm_num
    simp only [hideC, T, Fintype.sum_bool, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hopsC, this]; ring
  have hR : 0 < factor ρ.nb := Real.exp_pos _
  unfold boundC plantTermC
  have a := h1 G F α H ρ 𝒜 U event hs
  have b := h2 G F α H ρ 𝒜 U event hs
  have c : g ρ.nb = boxedAtC H ρ 𝒜 U event := h11 G F α H ρ 𝒜 U event hs
  have e : (G.n : ℝ) / 2 ^ 294 = 2 * (G.n / 2 ^ 295) := by rw [show (295 : ℕ) = 294 + 1 from rfl, pow_succ]; field_simp
  have f : 0 ≤ factor ρ.nb * (ρ.nb * (2 * 2 ^ (-139 : ℝ))) :=
    mul_nonneg hR.le (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have y0 : (0 : ℝ) ≤ G.n / 2 ^ 295 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  rw [hide_eq, e]; rw [c] at chain
  simp only [g] at chain
  beta_reduce at a b
  generalize (G.n : ℝ) / 2 ^ 295 = y, (ρ.nb : ℝ) * (2 * 2 ^ (-139 : ℝ)) = u at b f y0 ⊢
  linarith
end Moulin.Engine.End
