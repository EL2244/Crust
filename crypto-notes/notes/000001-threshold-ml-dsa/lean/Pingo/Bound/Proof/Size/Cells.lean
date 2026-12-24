import Pingo.Bound.Proof.Size.Sphere
/-! # Masses of cells

Near a point, both densities lie under the density at this point times `e^{-s t - a t²}`, and this lies under a polynomial that
is integrated exactly. -/
noncomputable section
namespace Pingo.Bound.Size
open MeasureTheory ProbabilityTheory Real Set Glaze intervalIntegral
open scoped ENNReal NNReal

lemma exp_le_poly {u : ℝ} (h : |u| ≤ 1) : exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + 5 / 96 * u ^ 4 := by
  have := (abs_le.1 (exp_bound h (n := 4) (by norm_num))).2
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u ^ 4)] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

lemma exp_neg_le {v : ℝ} (h : 0 ≤ v) : exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  have a := quadratic_le_exp_of_nonneg h
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - v + v ^ 2 / 2 by nlinarith [sq_nonneg (v - 1)]), pow_nonneg h 4]

/-- The coefficients of the polynomial over `e^{-s t - a t²}`. -/
def coef (s a : ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => -s | 2 => s ^ 2 / 2 - a | 3 => a * s - s ^ 3 / 6 | 4 => 5 / 96 * s ^ 4 - a * s ^ 2 / 2 + a ^ 2 / 2
  | 5 => a * s ^ 3 / 6 - a ^ 2 * s / 2 | 6 => a ^ 2 * s ^ 2 / 4 - 5 / 96 * a * s ^ 4 | 7 => -(a ^ 2 * s ^ 3 / 12)
  | _ => 5 / 192 * a ^ 2 * s ^ 4

/-- The polynomial over `e^{-s t - a t²}`. -/
def bend (s a t : ℝ) : ℝ := ∑ i ∈ Finset.range 9, coef s a i * t ^ i

lemma continuous_bend (s a : ℝ) : Continuous (bend s a) := by unfold bend; fun_prop

lemma exp_le_bend {s a t : ℝ} (h : |s * t| ≤ 1) (ha : 0 ≤ a) : exp (-(s * t) - a * t ^ 2) ≤ bend s a t := by
  have b := exp_le_poly (u := -(s * t)) (by rwa [abs_neg])
  rw [sub_eq_add_neg, exp_add]
  refine (mul_le_mul b (exp_neg_le (by positivity)) (exp_pos _).le ((exp_pos _).le.trans b)).trans (le_of_eq ?_)
  simp only [bend, Finset.sum_range_succ, Finset.sum_range_zero, coef]
  ring

lemma integral_bend (s a x y : ℝ) :
    ∫ t in x..y, bend s a t = ∑ i ∈ Finset.range 9, coef s a i * ((y ^ (i + 1) - x ^ (i + 1)) / (i + 1)) := by
  unfold bend
  rw [integral_finset_sum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [intervalIntegral.integral_const_mul, integral_pow]

lemma cell_bend {s a r : ℝ} (r0 : 0 ≤ r) (h : (s * r) ^ 2 ≤ 1) (ha : 0 ≤ a) : ∫ t in -r..r, bend s a t ≤
    2 * r * (1 + (s * r) ^ 2 / 6 + (s * r) ^ 4 / 96 - a * r ^ 2 / 3 + (a * r ^ 2) ^ 2 / 7) := by
  have e : ∫ t in -r..r, bend s a t = 2 * r * (1 + (s * r) ^ 2 / 6 + (s * r) ^ 4 / 96 - a * r ^ 2 / 3 + (a * r ^ 2) ^ 2 *
      (1 / 10 + (s * r) ^ 2 / 28 + 5 / 1728 * ((s * r) ^ 2) ^ 2) - a * r ^ 2 * ((s * r) ^ 2 / 10 + 5 / 672 * (s * r) ^ 4)) := by
    simp only [integral_bend, Finset.sum_range_succ, Finset.sum_range_zero, coef]
    push_cast
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b : ((s * r) ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) h
  have c : 0 ≤ a * r ^ 2 * ((s * r) ^ 2 / 10 + 5 / 672 * (s * r) ^ 4) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 1 / 10 + (s * r) ^ 2 / 28 + 5 / 1728 * ((s * r) ^ 2) ^ 2 ≤ 1 / 7 by linarith)
    (sq_nonneg (a * r ^ 2))]

lemma hat_bend {s a : ℝ} (h : s ^ 2 ≤ 1) (ha : 0 ≤ a) :
    ∫ u in (0 : ℝ)..1, ∫ t in -u..1 - u, bend s a t ≤ 1 + s ^ 2 / 12 + s ^ 4 / 288 - a / 6 + a ^ 2 / 18 := by
  have one (k : ℕ) : ∫ u in (0 : ℝ)..1, ((1 - u) ^ k - (-u) ^ k) = (1 - (-1) ^ k) / (k + 1) := by
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_comp_sub_left (fun x => x ^ k), integral_comp_neg (fun x => x ^ k), integral_pow, integral_pow]
    simp [pow_succ]; ring
  have e : ∫ u in (0 : ℝ)..1, ∫ t in -u..1 - u, bend s a t = 1 + s ^ 2 / 12 + s ^ 4 / 288 - a / 6 +
      a ^ 2 * (1 / 30 + s ^ 2 / 112 + 5 / 8640 * (s ^ 2) ^ 2) - a * (s ^ 2 / 30 + 5 / 2688 * s ^ 4) := by
    simp only [integral_bend]
    rw [integral_finset_sum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, one, Finset.sum_range_succ,
      Finset.sum_range_zero, coef]
    push_cast
    ring
  rw [e]
  have b : (s ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) h
  have c : 0 ≤ a * (s ^ 2 / 30 + 5 / 2688 * s ^ 4) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 1 / 30 + s ^ 2 / 112 + 5 / 8640 * (s ^ 2) ^ 2 ≤ 1 / 18 by linarith) (sq_nonneg a)]

lemma lintegral_Icc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : a ≤ b) (f0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, .ofReal (f x) = .ofReal (∫ x in a..b, f x) := by
  rw [integral_of_le h, ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono f0)]

/-! ## The cosine -/

lemma proj_apply {A : Set ℝ} (hA : MeasurableSet A) :
    projLaw 256 1 A = .ofReal (wallis 127)⁻¹ * ∫⁻ x in A ∩ Ioo (-1) 1, .ofReal ((1 - x ^ 2) ^ 127) := by
  rw [← lintegral_indicator_one hA, ← Measure.restrict_restrict hA, ← lintegral_indicator hA]
  refine (lintegral_proj 127 (measurable_one.indicator hA)).trans ?_
  congr 1
  exact lintegral_congr fun x => by by_cases h : x ∈ A <;> simp [h]

lemma wallis_le : (wallis 127)⁻¹ ≤ 6.376846072 := by
  rw [wallis]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

lemma proj_cell {x r : ℝ} (r0 : 0 ≤ r) (d0 : 0 < 1 - x ^ 2) (hu : (254 * x / (1 - x ^ 2) * r) ^ 2 ≤ 1) :
    projLaw 256 1 (Icc (x - r) (x + r)) ≤ .ofReal (6.376846072 * ((1 - x ^ 2) ^ 127 * (2 * r * (1 + (254 * x / (1 - x ^ 2) * r) ^ 2 / 6 +
      (254 * x / (1 - x ^ 2) * r) ^ 4 / 96 - 127 / (1 - x ^ 2) * r ^ 2 / 3 + (127 / (1 - x ^ 2) * r ^ 2) ^ 2 / 7)))) := by
  set s := 254 * x / (1 - x ^ 2) with hs
  set a := 127 / (1 - x ^ 2) with ha
  have a0 : 0 ≤ a := by positivity
  have near {y : ℝ} (h : y ∈ Icc (x - r) (x + r)) : exp (-(s * (y - x)) - a * (y - x) ^ 2) ≤ bend s a (y - x) := by
    refine exp_le_bend ?_ a0
    rw [← sq_le_one_iff_abs_le_one, mul_pow]
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [h.1]) (by linarith [h.2])) (sq_nonneg s)).trans (mul_pow s r 2 ▸ hu)
  have pt {y : ℝ} (h : y ∈ Icc (x - r) (x + r) ∩ Ioo (-1) 1) : (1 - y ^ 2) ^ 127 ≤ (1 - x ^ 2) ^ 127 * bend s a (y - x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (near h.1) (by positivity))
    have e : -(s * (y - x)) - a * (y - x) ^ 2 = (127 : ℕ) * ((1 - y ^ 2) / (1 - x ^ 2) - 1) := by
      rw [hs, ha]; push_cast; field_simp; ring
    rw [e, exp_nat_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by nlinarith [h.2.1, h.2.2]) ?_ _
    rw [← div_le_iff₀' d0]
    linarith [add_one_le_exp ((1 - y ^ 2) / (1 - x ^ 2) - 1)]
  rw [proj_apply measurableSet_Icc, ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal wallis_le) ?_
  refine (setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Ioo) fun y hy => ENNReal.ofReal_le_ofReal (pt hy)).trans ?_
  refine (lintegral_mono_set inter_subset_left).trans ?_
  have := continuous_bend s a
  rw [lintegral_Icc (by fun_prop) (by linarith) fun y hy => mul_nonneg (by positivity) ((exp_pos _).le.trans (near hy)),
    intervalIntegral.integral_const_mul, integral_comp_sub_right (bend s a), sub_sub_cancel_left, add_sub_cancel_left]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cell_bend r0 hu a0) (by positivity))

lemma proj_tail {c : ℝ} (h : 0.658 ≤ c) : projLaw 256 1 (Ici c) ≤ 2⁻¹ ^ 98 := by
  rw [proj_apply measurableSet_Ici]
  have pt {y : ℝ} (hy : y ∈ Ici c ∩ Ioo (-1) 1) : (1 - y ^ 2) ^ 127 ≤ (1 - 0.658 ^ 2) ^ 127 :=
    pow_le_pow_left₀ (by nlinarith [hy.2.1, hy.2.2]) (by nlinarith [show c ≤ y from hy.1]) _
  have a := (setLIntegral_mono' (μ := volume) (measurableSet_Ici.inter measurableSet_Ioo)
    fun y hy => ENNReal.ofReal_le_ofReal (pt hy)).trans (lintegral_mono_set inter_subset_right)
  rw [setLIntegral_const, volume_Ioo] at a
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal wallis_le) a).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma proj_neg : projLaw 256 1 (Iio 0) ≤ 2⁻¹ := by
  have := projLaw_prob 256 1
  have e : projLaw 256 1 (Iio 0) = projLaw 256 1 (Ioi 0) := by
    conv_lhs => rw [← projLaw_neg 256 1, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1; ext x; simp
  have s : projLaw 256 1 (Iio 0) + projLaw 256 1 (Ioi 0) ≤ 1 := by
    rw [← measure_union (by simp [disjoint_left]; exact fun _ h => h.le) measurableSet_Ioi]; exact prob_le_one
  rw [← e, ← two_mul] at s
  rwa [ENNReal.le_inv_iff_mul_le, mul_comm]

/-! ## The normal distribution -/

lemma lintegral_exp (μ : ℝ) (v : ℝ≥0) (t c : ℝ) :
    ∫⁻ y, .ofReal (exp (t * y + c)) ∂gaussianReal μ v = .ofReal (exp (μ * t + v * t ^ 2 / 2 + c)) := by
  have i := (integrable_exp_mul_gaussianReal (μ := μ) (v := v) t).mul_const (exp c)
  have m := congrFun (mgf_id_gaussianReal (μ := μ) (v := v)) t
  simp only [mgf, id] at m
  simp only [exp_add _ c]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => by positivity), MeasureTheory.integral_mul_const, m]

lemma normal_cell {μ n : ℝ} {v : ℝ≥0} (v0 : 0 < (v : ℝ)) (h : ((n - μ) / v) ^ 2 ≤ 1) :
    ∫⁻ u in Icc 0 1, gaussianReal μ v (Icc (n - u) (n + 1 - u)) ≤ .ofReal (gaussianPDFReal μ v n *
      (1 + ((n - μ) / v) ^ 2 / 12 + ((n - μ) / v) ^ 4 / 288 - 1 / (2 * v) / 6 + (1 / (2 * v)) ^ 2 / 18)) := by
  set s := (n - μ) / v with hs
  set a : ℝ := 1 / (2 * v) with ha
  have a0 : 0 ≤ a := by positivity
  have p0 := gaussianPDFReal_nonneg μ v n
  have cb := continuous_bend s a
  have near {t : ℝ} (ht : |t| ≤ 1) : exp (-(s * t) - a * t ^ 2) ≤ bend s a t :=
    exp_le_bend (by rw [abs_mul]; exact mul_le_one₀ ((sq_le_one_iff_abs_le_one s).1 h) (abs_nonneg _) ht) a0
  have pt (y : ℝ) : gaussianPDFReal μ v y = gaussianPDFReal μ v n * exp (-(s * (y - n)) - a * (y - n) ^ 2) := by
    rw [gaussianPDFReal, gaussianPDFReal, mul_assoc (√_)⁻¹, ← exp_add, hs, ha]
    congr 2; field_simp; ring
  have inner {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : gaussianReal μ v (Icc (n - u) (n + 1 - u)) ≤
      .ofReal (gaussianPDFReal μ v n * ∫ t in -u..1 - u, bend s a t) ∧ 0 ≤ ∫ t in -u..1 - u, bend s a t := by
    have b {y : ℝ} (hy : y ∈ Icc (n - u) (n + 1 - u)) : |y - n| ≤ 1 :=
      abs_le.2 ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩
    refine ⟨?_, integral_nonneg (by linarith) fun t ht => (exp_pos _).le.trans
      (near (abs_le.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩))⟩
    rw [gaussianReal_apply _ (by exact_mod_cast v0.ne')]
    refine (setLIntegral_mono' measurableSet_Icc (g := fun y => .ofReal (gaussianPDFReal μ v n * bend s a (y - n)))
      fun y hy => ENNReal.ofReal_le_ofReal ((pt y).trans_le (mul_le_mul_of_nonneg_left (near (b hy)) p0))).trans (le_of_eq ?_)
    rw [lintegral_Icc (by fun_prop) (by linarith) fun y hy => mul_nonneg p0 ((exp_pos _).le.trans (near (b hy))),
      intervalIntegral.integral_const_mul, integral_comp_sub_right (bend s a), sub_sub_cancel_left,
      show n + 1 - u - n = 1 - u by ring]
  refine (setLIntegral_mono' measurableSet_Icc fun u hu => (inner hu).1).trans ?_
  have c : Continuous fun u : ℝ => ∫ t in -u..1 - u, bend s a t := by simp only [integral_bend]; fun_prop
  rw [lintegral_Icc (by fun_prop) zero_le_one fun u hu => mul_nonneg p0 (inner hu).2, intervalIntegral.integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hat_bend h a0) p0)

end Pingo.Bound.Size
