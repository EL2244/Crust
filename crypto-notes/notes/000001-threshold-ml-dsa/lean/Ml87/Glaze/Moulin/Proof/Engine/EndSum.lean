import Ml87.Glaze.Moulin.Proof.Engine.EndJoin
-- A copy of `Moulin.Proof.Engine.EndSum`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal

theorem unroll {g T : ℕ → ℝ} {κ : ℝ} (hκ : 1 ≤ κ) (hT : ∀ i, 0 ≤ T i) (h : ∀ i, g i ≤ κ * (g (i + 1) + T i)) (n : ℕ) :
    g 0 ≤ κ ^ n * (g n + ∑ i ∈ range n, T i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : ∑ i ∈ range n, T i ≤ κ * ∑ i ∈ range n, T i := le_mul_of_one_le_left (sum_nonneg fun i _ => hT i) hκ
    refine ih.trans ?_
    rw [pow_succ, mul_assoc, sum_range_succ]
    gcongr
    linarith [h n]
theorem two_rpow_ge {y : ℝ} (hy : 0 ≤ y) : 1 + 0.6931 * y ≤ 2 ^ y := by
  rw [Real.rpow_def_of_pos two_pos]
  nlinarith [Real.add_one_le_exp (Real.log 2 * y), Real.log_two_gt_d9]
theorem rate : (2 : ℝ) ^ (-75.791 : ℝ) + 2 * (2 ^ (-94 : ℝ) + 2 ^ (-83 : ℝ)) ≤ 2 ^ (-75.77 : ℝ) := by
  have e (x y : ℝ) : (2 : ℝ) ^ (x + y) = 2 ^ x * 2 ^ y := Real.rpow_add two_pos x y
  have h1 := two_rpow_ge (y := 0.021) (by norm_num)
  have h2 := two_rpow_ge (y := 0.209) (by norm_num)
  have e1 : (2 : ℝ) ^ (-75.77 : ℝ) = 2 ^ (-75.791 : ℝ) * 2 ^ (0.021 : ℝ) := by rw [← e]; norm_num
  have e2 : (2 : ℝ) ^ (-75.791 : ℝ) = 2 ^ (-76 : ℝ) * 2 ^ (0.209 : ℝ) := by rw [← e]; norm_num
  have e3 : (2 : ℝ) ^ (-76 : ℝ) = 1 / 2 ^ 76 ∧ (2 : ℝ) ^ (-83 : ℝ) = 1 / 2 ^ 83 ∧ (2 : ℝ) ^ (-94 : ℝ) = 1 / 2 ^ 94 := by
    simp only [Real.rpow_neg zero_le_two, one_div]; norm_num
  have h4 : 1 / 2 ^ 76 * (1 + 0.6931 * 0.209) ≤ (2 : ℝ) ^ (-75.791 : ℝ) := by rw [e2, e3.1]; gcongr
  have h5 : (2 : ℝ) ^ (-75.791 : ℝ) * (1 + 0.6931 * 0.021) ≤ 2 ^ (-75.77 : ℝ) := by rw [e1]; gcongr
  rw [e3.2.1, e3.2.2]
  norm_num at h4 h5 ⊢; linarith
theorem PrM_mem (H : Bytes → Out) (p : M Bool) : 0 ≤ PrM H p ∧ PrM H p ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩
theorem whole (h1 : Plants) (h2 : Stops) (h3 : Draws) (h4 : Splits) (h5 : Isolates) (h6 : Covers) (h7 : Forms)
    (h8 : Tails) (h9 : Hops) (h10 : Redraws) (h11 : Ends) : Whole := by
  intro G F α H ρ 𝒜 U event hs
  set g : ℕ → ℝ := fun i => gameAt H ρ 𝒜 U event i none false
  set T : ℕ → ℝ := fun i => hops H ρ 𝒜 U event i false + hops H ρ 𝒜 U event i true + 2 * (7 * 2 ^ (-139 : ℝ))
  have ex (x : ℝ) : 1 ≤ Real.exp (2 ^ x) := Real.one_le_exp (by positivity)
  have hK : 1 ≤ twice ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (ex _) (ex _))
  have hT (i) : 0 ≤ T i := add_nonneg (add_nonneg (hops_nonneg ..) (hops_nonneg ..)) (by positivity)
  have step (i) : g i ≤ Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2 * (g (i + 1) + T i) := by
    refine (h3 G F α H ρ 𝒜 U event hs i).trans ?_
    rw [mul_assoc]; gcongr
    obtain ⟨a, b⟩ := h4 G F α H ρ 𝒜 U event hs i
    have c := one_run (𝒜 := 𝒜) h5 h6 h7 h8 h9 h10 hs i
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hK)]
  have hr : (Real.exp (2 ^ (-75.791 : ℝ)) * twice ^ 2) ^ ρ.nb ≤ factor ρ.nb := by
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
end Moulin.Engine.End
