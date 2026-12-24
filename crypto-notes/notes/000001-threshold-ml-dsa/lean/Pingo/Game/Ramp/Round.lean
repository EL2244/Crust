import JointTest.Statement.Core
import Common.Tools.GaussFraction
import Common.Tools.GaussBand
/-! A normal value, rounded by a discrete Gaussian, is nearly a discrete Gaussian of the summed variance. -/
noncomputable section
namespace Pingo.Game.Ramp
open MeasureTheory ProbabilityTheory Real Finset Common Common.Gauss JointTest
open scoped ENNReal

theorem lintegral_each {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ e, ∏ i, f i (e i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ (fun i (e : ι → ℝ) => f i (e i)) (iIndepFun_pi fun i => (hf i).aemeasurable)
    fun i => (hf i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

theorem measurable_gauss {s : ℝ} (hs : s ≠ 0) (z : ℤ) : Measurable fun u => gauss s u z := by
  simp only [← ofReal_dpm hs]; exact (measurable_dpm s z).ennreal_ofReal

theorem measurable_around {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) (h2 : σ.2 ≠ 0) (z : Pair) : Measurable fun u : RealPair => around σ u z := by
  simp only [around, indep₂_apply]
  exact (Finset.measurable_prod _ fun i _ => (measurable_gauss h1 _).comp (by fun_prop)).mul
    (Finset.measurable_prod _ fun i _ => (measurable_gauss h2 _).comp (by fun_prop))

/-- The convolution of two normal densities. -/
theorem blur {a g s M : ℝ} (ha : 0 < a) (hg : 0 < g) (hs : 0 < s) (h : s ^ 2 = (M * a) ^ 2 + g ^ 2) (x : ℝ) :
    ∫⁻ e, .ofReal (phi1 g (x - M * e)) ∂gaussianReal 0 (a ^ 2).toNNReal = .ofReal (phi1 s x) := by
  have ht : 0 < a * g / s := by positivity
  have key (e) : phi1 a (e - 0) * phi1 g (x - M * e) = phi1 s x * phi1 (a * g / s) (e - M * a ^ 2 * x / s ^ 2) := by
    unfold phi1 rho
    rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add]
    have : -(e - 0) ^ 2 / (2 * a ^ 2) + -(x - M * e) ^ 2 / (2 * g ^ 2) -
        (-x ^ 2 / (2 * s ^ 2) + -(e - M * a ^ 2 * x / s ^ 2) ^ 2 / (2 * (a * g / s) ^ 2)) =
        (e ^ 2 * s ^ 2 - a ^ 2 * x ^ 2) * (s ^ 2 - ((M * a) ^ 2 + g ^ 2)) / (2 * a ^ 2 * g ^ 2 * s ^ 2) := by field_simp; ring
    rw [← h, sub_self, mul_zero, zero_div, sub_eq_zero] at this
    rw [this]; congr 1; field_simp
  have e0 : (a ^ 2).toNNReal = sq0 a := NNReal.eq (by rw [Real.toNNReal_of_nonneg (sq_nonneg a)]; rfl)
  have m : Measurable fun e => ENNReal.ofReal (phi1 g (x - M * e)) :=
    ((continuous_phi1 g).measurable.comp (by fun_prop)).ennreal_ofReal
  rw [e0, gaussianReal_of_var_ne_zero _ (sq0_ne ha), lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) m]
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_eq_phi1 ha, ← ENNReal.ofReal_mul (phi1_pos ha _).le, key,
    ENNReal.ofReal_mul (phi1_pos hs _).le, ← gaussianPDFReal_eq_phi1 ht]
  rw [lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal, lintegral_gaussianPDFReal_eq_one _ (sq0_ne ht), mul_one]

/-- One coefficient, with the errors of both sums. -/
theorem round_one {a g s M α β : ℝ} (ha : 0 < a) (hα : 1 ≤ α) (hg : α ≤ g) (hβ : 1 ≤ β) (hs : β ≤ s)
    (h : s ^ 2 = (M * a) ^ 2 + g ^ 2) (u : ℝ) (z : ℤ) :
    let sim := ∫⁻ e, gauss g (M * e + u) z ∂gaussianReal 0 (a ^ 2).toNNReal
    gauss s u z ≤ .ofReal ((1 + delta α) / (1 - delta β)) * sim ∧ sim ≤ .ofReal ((1 + delta β) / (1 - delta α)) * gauss s u z := by
  intro sim
  have g0 : 0 < g := by linarith
  have s0 : 0 < s := by linarith
  have pa := one_add_delta_pos α; have pb := one_add_delta_pos β
  have na := Gauss.one_sub_delta_pos hα; have nb := Gauss.one_sub_delta_pos hβ
  have scaled (c : ℝ) (hc : 0 ≤ c) : ∫⁻ e, .ofReal (c * phi1 g (z - (M * e + u))) ∂gaussianReal 0 (a ^ 2).toNNReal =
      .ofReal (c * phi1 s (z - u)) := by
    simp only [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← blur ha g0 s0 h]
    exact congrArg _ (lintegral_congr fun e => by congr 2; ring)
  have lo : .ofReal ((1 + delta α)⁻¹ * phi1 s (z - u)) ≤ sim := by
    rw [← scaled _ (by positivity)]
    exact lintegral_mono fun e => by rw [← ofReal_dpm g0.ne']; exact ENNReal.ofReal_le_ofReal (dpm_mem hα hg _ z).1
  have hi : sim ≤ .ofReal ((1 - delta α)⁻¹ * phi1 s (z - u)) := by
    rw [← scaled _ (by positivity)]
    exact lintegral_mono fun e => by rw [← ofReal_dpm g0.ne']; exact ENNReal.ofReal_le_ofReal (dpm_mem hα hg _ z).2
  have t := dpm_mem hβ hs u z
  rw [← ofReal_dpm s0.ne']
  constructor
  · refine le_trans ?_ (mul_le_mul_right lo _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (t.2.trans_eq (by field_simp))
  · refine hi.trans (le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal t.1) _))
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

/-- The mass of the rounded pair is the product of the masses of its coefficients. -/
theorem rounded_apply {g : ℝ × ℝ} (g1 : g.1 ≠ 0) (g2 : g.2 ≠ 0) (a : ℝ × ℝ) (M : ℝ) (u : RealPair) (z : Pair) :
    ∫⁻ e, around g (M • e + u) z ∂(normal 5 a.1).prod (normal 6 a.2) =
      (∏ i, ∫⁻ e, gauss g.1 (M * e + u.1 i) (z.1 i) ∂gaussianReal 0 (a.1 ^ 2).toNNReal) *
        ∏ i, ∫⁻ e, gauss g.2 (M * e + u.2 i) (z.2 i) ∂gaussianReal 0 (a.2 ^ 2).toNNReal := by
  have m {s : ℝ} (hs : s ≠ 0) (c : ℝ) (k : ℤ) : Measurable fun e : ℝ => gauss s (M * e + c) k :=
    (measurable_gauss hs k).comp (by fun_prop)
  have m' {n : ℕ} {s : ℝ} (hs : s ≠ 0) (c : Fin n → ℝ) (k : Fin n → ℤ) :
      Measurable fun e : Fin n → ℝ => ∏ i, gauss s (M * e i + c i) (k i) :=
    Finset.measurable_prod _ fun i _ => (m hs _ _).comp (measurable_pi_apply i)
  rw [← lintegral_each _ fun i => m g1 _ _, ← lintegral_each _ fun i => m g2 _ _,
    ← lintegral_prod_mul (m' g1 _ _).aemeasurable (m' g2 _ _).aemeasurable]
  exact lintegral_congr fun e => indep₂_apply _ _ z

theorem prod_le_pow {n : ℕ} (k : ℝ≥0∞) (x y : Fin n → ℝ≥0∞) (h : ∀ i, x i ≤ k * y i) : ∏ i, x i ≤ k ^ n * ∏ i, y i :=
  (prod_le_prod' fun i _ => h i).trans_eq (by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin])
theorem split {n m : ℕ} (k : ℝ≥0∞) (x y : Fin n → ℝ≥0∞) (x' y' : Fin m → ℝ≥0∞) (h : ∀ i, x i ≤ k * y i)
    (h' : ∀ i, x' i ≤ k * y' i) : (∏ i, x i) * ∏ i, x' i ≤ k ^ (n + m) * ((∏ i, y i) * ∏ i, y' i) := by
  rw [pow_add, mul_mul_mul_comm]; exact mul_le_mul' (prod_le_pow k x y h) (prod_le_pow k x' y' h')

/-- The mean under a mixture, from its masses. -/
theorem lintegral_mean {X β : Type} [MeasurableSpace X] [Countable β] (μ : Measure X) {κ : X → PMF β}
    (m : ∀ z, Measurable fun e => κ e z) (Ψ : β → ℝ≥0∞) : ∫⁻ e, mean (κ e) Ψ ∂μ = ∑' z, (∫⁻ e, κ e z ∂μ) * Ψ z := by
  simp only [mean]
  rw [lintegral_tsum fun z => ((m z).mul_const _).aemeasurable]
  exact tsum_congr fun z => lintegral_mul_const _ (m z)
theorem tsum_le_mul {β : Type} {f g : β → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ z, f z ≤ k * g z) (Ψ : β → ℝ≥0∞) :
    ∑' z, f z * Ψ z ≤ k * ∑' z, g z * Ψ z := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun z => (mul_le_mul_left (h z) _).trans_eq (mul_assoc ..)

/-- Both orders, for any scale `M`, a rounding of widths `g ≥ α` and sums of widths `s ≥ β`. -/
theorem round_pair {a g s : ℝ × ℝ} {M α β : ℝ} (a1 : 0 < a.1) (a2 : 0 < a.2) (hα : 1 ≤ α) (g1 : α ≤ g.1) (g2 : α ≤ g.2) (hβ : 1 ≤ β)
    (s1 : β ≤ s.1) (s2 : β ≤ s.2) (h1 : s.1 ^ 2 = (M * a.1) ^ 2 + g.1 ^ 2) (h2 : s.2 ^ 2 = (M * a.2) ^ 2 + g.2 ^ 2)
    (u : RealPair) (Ψ : Pair → ℝ≥0∞) {n : ℕ} (hn : n = 2816) :
    mean (around s u) Ψ ≤ .ofReal ((1 + delta α) / (1 - delta β)) ^ n *
      ∫⁻ e, mean (around g (M • e + u)) Ψ ∂(normal 5 a.1).prod (normal 6 a.2) ∧
    ∫⁻ e, mean (around g (M • e + u)) Ψ ∂(normal 5 a.1).prod (normal 6 a.2) ≤
      .ofReal ((1 + delta β) / (1 - delta α)) ^ n * mean (around s u) Ψ := by
  have n1 : g.1 ≠ 0 := (one_pos.trans_le (hα.trans g1)).ne'
  have n2 : g.2 ≠ 0 := (one_pos.trans_le (hα.trans g2)).ne'
  obtain rfl : n = 5 * 256 + 6 * 256 := hn
  rw [lintegral_mean _ fun z => by
    simp only [around, indep₂_apply]
    exact (Finset.measurable_prod _ fun i _ => (measurable_gauss n1 _).comp (by fun_prop)).mul
      (Finset.measurable_prod _ fun i _ => (measurable_gauss n2 _).comp (by fun_prop))]
  refine ⟨tsum_le_mul (fun z => ?_) Ψ, tsum_le_mul (fun z => ?_) Ψ⟩ <;> rw [rounded_apply n1 n2, around, indep₂_apply]
  · exact split _ _ _ _ _ (fun i => (round_one a1 hα g1 hβ s1 h1 _ _).1) fun i => (round_one a2 hα g2 hβ s2 h2 _ _).1
  · exact split _ _ _ _ _ (fun i => (round_one a1 hα g1 hβ s1 h1 _ _).2) fun i => (round_one a2 hα g2 hβ s2 h2 _ _).2

theorem round_near {a ϱ : ℝ × ℝ} (h1 : 0 < a.1) (h2 : 0 < a.2) (r1 : (1024 * a.1) ^ 2 + 9 ≤ ϱ.1) (r2 : (1024 * a.2) ^ 2 + 9 ≤ ϱ.2)
    (u : RealPair) (Ψ : Pair → ℝ≥0∞) :
    let sim := ∫⁻ e, mean (around (√(ϱ.1 - (1024 * a.1) ^ 2), √(ϱ.2 - (1024 * a.2) ^ 2)) ((1024 : ℝ) • e + u)) Ψ
      ∂(normal 5 a.1).prod (normal 6 a.2)
    mean (around (√ϱ.1, √ϱ.2) u) Ψ ≤ .ofReal (Real.exp (2⁻¹ ^ 230)) * sim ∧
      sim ≤ .ofReal (Real.exp (2⁻¹ ^ 230)) * mean (around (√ϱ.1, √ϱ.2) u) Ψ := by
  have three {x : ℝ} (h : 9 ≤ x) : 3 ≤ √x := le_sqrt_of_sq_le (by linarith)
  have sum {x y : ℝ} (h : y ^ 2 + 9 ≤ x) : √x ^ 2 = y ^ 2 + √(x - y ^ 2) ^ 2 := by
    rw [sq_sqrt (by nlinarith [sq_nonneg y]), sq_sqrt (by linarith)]; ring
  have k : ENNReal.ofReal ((1 + delta 3) / (1 - delta 3)) ^ 2816 ≤ .ofReal (Real.exp (2⁻¹ ^ 230)) := by
    rw [← ENNReal.ofReal_pow (div_nonneg (one_add_delta_pos _).le (Gauss.one_sub_delta_pos (by norm_num)).le), div_pow,
      ← exp_logBand (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (logBand_three_le.trans ?_))
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have := round_pair (a := a) (g := (√(ϱ.1 - (1024 * a.1) ^ 2), √(ϱ.2 - (1024 * a.2) ^ 2))) (s := (√ϱ.1, √ϱ.2)) (M := 1024)
    (α := 3) (β := 3) h1 h2 (by norm_num) (three (by linarith)) (three (by linarith)) (by norm_num)
    (three (by nlinarith [sq_nonneg (1024 * a.1)])) (three (by nlinarith [sq_nonneg (1024 * a.2)])) (sum r1) (sum r2) u Ψ rfl
  exact ⟨this.1.trans (mul_le_mul_left k _), this.2.trans (mul_le_mul_left k _)⟩
end Pingo.Game.Ramp
