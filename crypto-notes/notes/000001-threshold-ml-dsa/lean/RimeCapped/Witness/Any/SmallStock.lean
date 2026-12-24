import RimeCapped.Witness.Any.Premises
import RimeCapped.Witness.Small
import RimeCapped.Proof.Check.Squares
/-! # The stock row: admission and the clipped mass -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset MeasureTheory ProbabilityTheory Real Common Row
open RimeCapped.Wit (small smallChoice small_en)
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

/-- The mean of exp(t y²) under a real Gaussian of variance v. -/
theorem lintegral_square {v t D : ℝ} (hv : 0 < v) (hD : D = 1 - 2 * t * v) (D0 : 0 < D) :
    ∫⁻ y, .ofReal (exp (t * y ^ 2)) ∂gaussianReal 0 v.toNNReal = .ofReal (√D)⁻¹ := by
  have key (y : ℝ) : gaussianPDF 0 v.toNNReal y * .ofReal (exp (t * y ^ 2)) = .ofReal (√D)⁻¹ * gaussianPDF 0 (v / D).toNNReal y := by
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, coe_toNNReal _ hv.le, coe_toNNReal _ (div_pos hv D0).le, mul_assoc, ← exp_add, ← mul_assoc,
      ← mul_inv, ← sqrt_mul D0.le]
    congr 2
    · congr 1; field_simp
    · field_simp; rw [hD]; ring
  rw [gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 hv).ne', lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ (toNNReal_pos.2 (div_pos hv D0)).ne', mul_one]
theorem lintegral_energy {n : ℕ} {v t b : ℝ} (hv : 0 < v) (h : exp (-(2 * b)) ≤ 1 - 2 * t * v) :
    ∫⁻ y, .ofReal (exp (t * energy y)) ∂normal n √v ≤ .ofReal (exp (n * 256 * b)) := by
  have D0 := (exp_pos _).trans_le h
  have one : (√(1 - 2 * t * v))⁻¹ ≤ exp b := by
    rw [inv_le_comm₀ (sqrt_pos.2 D0) (exp_pos _), ← exp_neg]
    exact le_sqrt_of_sq_le (by rwa [← exp_nat_mul, Nat.cast_ofNat, mul_neg])
  simp only [energy, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [normal, Check.lintegral_pi_prod _ (f := fun _ y => .ofReal (exp (t * y ^ 2))) fun i => by fun_prop]
  simp only [sq_sqrt hv.le, lintegral_square hv rfl D0]
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) one _).trans_eq ?_)
  rw [← exp_nat_mul]; push_cast; rfl
variable {m : ℕ} {C : One}
theorem stock_nu {c : Challenge} (hc : Peak 2401 c) (I : Places m) (x : Centre) :
    1000 * nu (ρ := (stock m C).ρ) I c x ^ 2 ≤ 2401000 / 24000 ^ 2 * energy x.1 + 2401000 / 8184 ^ 2 * energy x.2 := by
  have v (p : Place) : (8184 : ℝ) ^ 2 ≤ var (ρ := (stock m C).ρ) I p := by
    unfold var; split_ifs
    exacts [le_rfl, show (8184 : ℝ) ^ 2 ≤ 16368 ^ 2 by norm_num]
  have h1 : ∑ i, ((stock m C).ρ.shift c x).1 i * ((stock m C).ρ.shift c x).1 i / (stock m C).ρ.V1 = energy (scale c x.1) / 24000 ^ 2 := by
    rw [energy, sum_div]
    exact sum_congr rfl fun i _ => show (1 - 0) * scale c x.1 i * ((1 - 0) * scale c x.1 i) / 24000 ^ 2 = scale c x.1 i ^ 2 / 24000 ^ 2 by ring
  have h2 : ∑ p, ((stock m C).ρ.shift c x).2 p * ((stock m C).ρ.shift c x).2 p / var (ρ := (stock m C).ρ) I p ≤ energy (scale c x.2) / 8184 ^ 2 := by
    rw [energy, sum_div]
    refine sum_le_sum fun p _ => (div_le_div_of_nonneg_left (mul_self_nonneg _) (by norm_num) (v p)).trans_eq ?_
    exact show (1 - 0) * scale c x.2 p * ((1 - 0) * scale c x.2 p) / 8184 ^ 2 = scale c x.2 p ^ 2 / 8184 ^ 2 by ring
  have p1 := hc.lift x.1; have p2 := hc.lift x.2
  unfold nu Row.inner
  rw [sq_sqrt (add_nonneg (h1.symm ▸ div_nonneg (energy_nonneg _) (by norm_num))
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (le_trans (by norm_num) (v p)))), h1]
  linarith
theorem exp_neg_le {x y : ℝ} (n : ℕ) (hx : 0 ≤ x) (h : 1 ≤ y * ∑ i ∈ range n, x ^ i / i.factorial) (hy : 0 ≤ y) : exp (-x) ≤ y := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx n) hy)
theorem stock_admissible {c : Challenge} (hc : Peak 2401 c) (I : Places m) : Admissible (ρ := (stock m C).ρ) I c := by
  have (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  have a := lintegral_energy (n := 5) (v := 25 / 3) (t := 2401000 / 24000 ^ 2) (b := 0.037) (by norm_num)
    (exp_neg_le 3 (by norm_num) (by norm_num [sum_range_succ]) (by norm_num))
  have b := lintegral_energy (n := 6) (v := 25 / 3) (t := 2401000 / 8184 ^ 2) (b := 0.457) (by norm_num)
    (exp_neg_le 7 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num))
  refine (lintegral_mono (g := fun x : Centre => .ofReal (exp (2401000 / 24000 ^ 2 * energy x.1)) * .ofReal (exp (2401000 / 8184 ^ 2 * energy x.2)))
    fun x => ?_).trans ?_
  · refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal (le_of_le_of_eq (exp_le_exp.2 ?_) (exp_add _ _))) (ENNReal.ofReal_mul (exp_pos _).le)
    have := stock_nu (C := C) hc I x
    change 1000 * _ - (0 * energy x.1 + 0 * energy x.2 - 0) ≤ _
    linarith
  have m (n : ℕ) (t : ℝ) : Measurable fun y : Fin n → ℝ => ENNReal.ofReal (exp (t * energy y)) := by unfold energy; fun_prop
  rw [lintegral_prod_mul (f := fun y : Vec 5 ℝ => .ofReal (exp (2401000 / 24000 ^ 2 * energy y)))
    (g := fun y : Vec 6 ℝ => .ofReal (exp (2401000 / 8184 ^ 2 * energy y))) (m _ _).aemeasurable (m _ _).aemeasurable]
  refine (mul_le_mul' a b).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num [stock]))

theorem stock_wide (z : ℝ) : max (smallChoice.wide 50 1 z) 0 ≤ z ^ 2 / 9 := by
  refine max_le ?_ (by positivity)
  have l : 3.5 ≤ log 50 := by
    rw [le_log_iff_exp_le (by norm_num)]
    refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) two_ne_zero).1 ?_
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * 3.5 = (7 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 7).trans (by norm_num)
  have w : (z / √(1 - 1 / 4)) ^ 2 = z ^ 2 * 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; ring
  change 1 * z / √(1 - 1 / 4) + 1 ^ 2 / 2 - log 50 ≤ _
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (z / √(1 - 1 / 4) - 6)]
theorem stock_clip : smallChoice.clip 50 1 ≤ 1 / 2 := by
  have two : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at this
    exact this.symm
  have int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have h : ∫ z, max (smallChoice.wide 50 1 z) 0 ∂gaussianReal 0 1 ≤ 1 / 9 := by
    refine (integral_mono_of_nonneg (.of_forall fun z => le_max_right _ _) (int.div_const 9) (.of_forall stock_wide)).trans_eq ?_
    rw [integral_div, two]
  have h0 : 0 ≤ ∫ z, max (smallChoice.wide 50 1 z) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  refine (mul_le_mul small_en (add_le_add h (show _ ≤ (50 : ℝ) * (1 / 2 ^ 57) from le_rfl))
    (add_nonneg h0 (show (0 : ℝ) ≤ 50 * (1 / 2 ^ 57) by positivity)) (by norm_num)).trans (by norm_num)
end RimeCapped.Any.Wit
