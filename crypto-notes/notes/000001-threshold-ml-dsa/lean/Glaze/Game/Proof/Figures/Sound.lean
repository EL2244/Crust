import Glaze.Game.Proof.Figures.Cells
import Glaze.Game.Proof.Figures.Cover
import Glaze.Game.Proof.Figures.Inversion
/-! # The check of a row is sound -/
noncomputable section
namespace Glaze.Game.Qty
open MeasureTheory ProbabilityTheory Real Finset Glaze.Proof.Table Pingo.Scores.Proof

theorem exp_le_expUp {x : ℝ} {q : ℚ} (h : x ≤ q) (hq : q ≤ 4096) : exp x ≤ expUp q := (exp_le_exp.2 h).trans (le_expUp hq)

/-! ## The transform of the covering measure -/
/-- On the negative side the smaller slope adds at most the difference of the exponents. -/
theorem exp_excess_le {l h t : ℝ} (l0 : 0 ≤ l) (hl : l ≤ h) (t0 : 0 ≤ t) (x : ℝ) :
    exp (t * excess l h x) ≤ exp (t * h * x) + (h - l) * t / 2 * (|x| - x) := by
  rcases le_total 0 x with c | c
  · rw [excess_pos c, abs_of_nonneg c, sub_self, mul_zero, add_zero, mul_assoc]
  · obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, (neg_neg x).symm⟩
    have y0 : 0 ≤ y := by linarith
    have d : 0 ≤ (h - l) * t * y := mul_nonneg (mul_nonneg (sub_nonneg.2 hl) t0) y0
    have u : exp (t * -(l * y)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg t0 (mul_nonneg l0 y0)])
    have e := add_one_le_exp (-((h - l) * t * y))
    rw [excess_neg y0, abs_neg, abs_of_nonneg y0, show t * h * -y = t * -(l * y) + -((h - l) * t * y) by ring, exp_add]
    nlinarith [exp_pos (t * -(l * y))]

theorem blur_mgf {b t : ℝ} {z : ℚ} (hb : 0 ≤ b) (t0 : 0 ≤ t) (hz : t * b ≤ z) (z4 : z ≤ 4) : ∫ y, exp (t * y) ∂blur b ≤ blurUp z := by
  have tb := mul_nonneg t0 hb
  have z0 : (0 : ℚ) ≤ z := by exact_mod_cast tb.trans hz
  have i : Integrable (fun x : ℝ => x) (gaussianReal 0 (π / 2 * (b / 2 ^ 14) ^ 2).toNNReal) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  rw [blur, integral_map excess_continuous.measurable.aemeasurable (by fun_prop)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    ((integrable_exp_mul_gaussianReal (t * 23.6)).add ((i.abs.sub i).const_mul ((23.6 - 18.25) * t / 2)))
    (.of_forall (exp_excess_le (by norm_num) (by norm_num) t0))).trans ?_
  have j : Integrable (fun x : ℝ => |x| - x) _ := i.abs.sub i
  have m := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (π / 2 * (b / 2 ^ 14) ^ 2).toNNReal)) (t * 23.6)
  rw [mgf, Real.coe_toNNReal _ (by positivity)] at m
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add (integrable_exp_mul_gaussianReal _) (j.const_mul _), integral_const_mul, integral_sub i.abs i,
    integral_abs_gaussian, integral_id_gaussianReal, m, abs_of_nonneg (by positivity)]
  have a : exp (0 * (t * 23.6) + π / 2 * (b / 2 ^ 14) ^ 2 * (t * 23.6) ^ 2 / 2) ≤ expUp ((23.6 * 1.2534 * z / 2 ^ 14) ^ 2 / 2) := by
    refine exp_le_expUp ?_ (by nlinarith)
    have := pow_le_pow_left₀ tb hz 2
    push_cast
    nlinarith [pi_lt_d4, mul_le_mul (show π / 2 ≤ 1.2534 ^ 2 by linarith [pi_lt_d4]) this (by positivity) (by positivity)]
  have o : (1 : ℝ) ≤ expUp ((23.6 * 1.2534 * z / 2 ^ 14) ^ 2 / 2) := (one_le_exp (by positivity)).trans a
  refine le_ru' ?_
  generalize expUp ((23.6 * 1.2534 * z / 2 ^ 14) ^ 2 / 2) = u at *
  have z0 : (0 : ℝ) ≤ z := tb.trans hz
  push_cast
  nlinarith [mul_nonneg z0 (sub_nonneg.2 o), mul_nonneg (mul_nonneg z0 z0) (zero_le_one.trans o)]

theorem norm_transform (μ : Measure ℝ) (t w : ℝ) : ‖∫ y : ℝ, Complex.exp ((t + w * Complex.I) * y) ∂μ‖ ≤ ∫ y, exp (t * y) ∂μ :=
  (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_exp_line])
theorem integrable_cexp {μ : Measure ℝ} {t : ℝ} (h : Integrable (fun y => exp (t * y)) μ) (w : ℝ) :
    Integrable (fun y : ℝ => Complex.exp ((t + w * Complex.I) * y)) μ :=
  h.mono' (by fun_prop) (.of_forall fun y => (norm_exp_line ..).le)
theorem worst_transform (b : ℝ) (s : ℂ) : ∫ y : ℝ, Complex.exp (s * y) ∂worst b =
    Complex.exp (s * margin b) * (bareTransform (s * b) * ∫ y : ℝ, Complex.exp (s * y) ∂blur b) := by
  rw [worst, integral_map (by fun_prop) (by fun_prop), bareTransform, ← integral_prod_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [← Complex.exp_add]; push_cast; congr 1; ring
theorem extreme_mgf (b t : ℝ) : ∫ y, exp (t * y) ∂extreme b = exp (t * (margin b + 23.6 * (1 + 2⁻¹ ^ 16) * b)) * ∫ y, exp (t * y) ∂blur b := by
  rw [extreme, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp only [← exp_add, mul_add t _ _]

theorem cover_transform {b z : ℚ} {t : ℝ} (hb : 0.08 ≤ b ∧ b ≤ 0.17) (z4 : z ≤ 4) (t0 : 0 ≤ t) (hz : t * b ≤ z) (w : ℝ) :
    ‖∫ y : ℝ, Complex.exp ((t + w * Complex.I) * y) ∂cover b‖ ≤
      factorUp b z * ‖bareTransform ((t + w * Complex.I) * (b : ℝ))‖ + rareUp b z ∧ 0 ≤ factorUp b z ∧ 0 ≤ rareUp b z := by
  have b0 : 0 < b := by linarith [hb.1]
  have b0' : (0 : ℝ) < b := Rat.cast_pos.2 b0
  have m := blur_mgf b0'.le t0 hz z4
  have m0 : 0 ≤ ∫ y, exp (t * y) ∂blur b := integral_nonneg fun _ => (exp_pos _).le
  have q : z / b * marginQ b ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one b0, marginQ]; nlinarith [hb.1, hb.2]
  have g : t * margin b ≤ (z / b * marginQ b : ℚ) := by
    have : (marginQ b : ℝ) = margin b := by rw [marginQ, margin]; push_cast; rfl
    rw [Rat.cast_mul, Rat.cast_div, this]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ b0').2 hz) (by unfold margin; positivity)
  have k1 : (2 : ℝ) ^ (-21.5 : ℝ) ≤ 3.38 / 10 ^ 7 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-21.5 * (2 : ℕ) : ℝ) = -(43 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  have k2 : (2 : ℝ) ^ (-169.9 : ℝ) ≤ 2⁻¹ ^ 169 := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have f : (1 + (2 : ℝ) ^ (-21.5 : ℝ)) * (exp (t * margin b) * ∫ y, exp (t * y) ∂blur b) ≤ factorUp b z := by
    refine le_ru' ?_
    have := exp_le_expUp g (q.trans (by norm_num))
    generalize expUp (z / b * marginQ b) = u at *
    push_cast
    rw [mul_assoc]
    exact mul_le_mul (by linarith) (mul_le_mul this m m0 ((exp_pos _).le.trans this)) (by positivity) (by positivity)
  have r : (2 : ℝ) ^ (-169.9 : ℝ) * ∫ y, exp (t * y) ∂extreme b ≤ rareUp b z := by
    refine le_ru' ?_
    have := exp_le_expUp (x := t * (margin b + 23.6 * (1 + 2⁻¹ ^ 16) * b)) (q := z / b * marginQ b + 23.6 * (1 + 2⁻¹ ^ 16) * z)
      (by rw [Rat.cast_add]; generalize z / b * marginQ b = u at *; push_cast; linarith) (by linarith)
    generalize expUp (z / b * marginQ b + 23.6 * (1 + 2⁻¹ ^ 16) * z) = u at *
    rw [extreme_mgf, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, mul_assoc _ (u : ℝ)]
    exact mul_le_mul k2 (mul_le_mul this m m0 ((exp_pos _).le.trans this)) (by positivity) (by positivity)
  refine ⟨?_, Rat.cast_nonneg.1 (le_trans (by positivity) f), Rat.cast_nonneg.1 (le_trans (mul_nonneg (by positivity)
    (integral_nonneg fun _ => (exp_pos _).le)) r)⟩
  have n1 : (1 + 2 ^ (-21.5 : ℝ) : ENNReal) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, two_rpow_ne_top _⟩
  rw [cover, integral_add_measure ((integrable_cexp (integrable_exp_worst _ _) w).smul_measure n1)
    ((integrable_cexp (integrable_exp_extreme _ _) w).smul_measure (two_rpow_ne_top _)), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_add ENNReal.one_ne_top (two_rpow_ne_top _), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, worst_transform]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul, norm_mul, norm_exp_line, Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right f (norm_nonneg _))
    rw [mul_assoc, mul_assoc, mul_comm (∫ y, exp (t * y) ∂blur b)]
    gcongr
    exact norm_transform ..
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_transform ..) (by positivity)).trans r

theorem bare_le {u : ℝ} {a : ℕ} (ha : 0 < a ∧ a ≤ 1312) (u0 : 0 ≤ u) (hu : u ≤ a / 243) (o : u = a / 243 ∨ 1 ≤ realUp coefs a) :
    ∫ y, exp (u * y) ∂bare ≤ realUp coefs a := by
  have s := realUp_spec ha.2
  rcases o with rfl | o
  · exact s
  have o : (1 : ℝ) ≤ realUp coefs a := by exact_mod_cast o
  have a0 : (0 : ℝ) < a / 243 := by have := ha.1; positivity
  generalize (a / 243 : ℝ) = z at *
  have θ : u / z ≤ 1 := (div_le_one a0).2 hu
  refine (integral_mono (g := fun y => (1 - u / z) + u / z * exp (z * y)) (integrable_exp_bare u)
    ((integrable_const _).add ((integrable_exp_bare z).const_mul _)) fun y => ?_).trans ?_
  · have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (z * y)) (sub_nonneg.2 θ) (div_nonneg u0 a0.le) (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
    rwa [← mul_assoc, div_mul_cancel₀ _ a0.ne'] at this
  · rw [integral_add (integrable_const _) ((integrable_exp_bare z).const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
    nlinarith [mul_le_mul_of_nonneg_left s (div_nonneg u0 a0.le), mul_nonneg (sub_nonneg.2 θ) (sub_nonneg.2 o)]

theorem le_coverUp {b : ℚ} {t : ℝ} {a : ℕ} (hb : 0.08 ≤ b ∧ b ≤ 0.17) (ha : 0 < a ∧ a ≤ 972) (t0 : 0 ≤ t) (hz : t * b ≤ a / 243)
    (o : t * b = a / 243 ∨ 1 ≤ realUp coefs a) : coverMgf b t ≤ coverUp coefs b a := by
  have a4 : (a / 243 : ℚ) ≤ 4 := by
    have : (a : ℚ) ≤ 972 := by exact_mod_cast ha.2
    linarith
  obtain ⟨c, f0, -⟩ := cover_transform (z := a / 243) hb a4 t0 (by push_cast; exact hz) 0
  have e : ∫ y : ℝ, Complex.exp ((t + (0 : ℝ) * Complex.I) * y) ∂cover b = (coverMgf b t : ℝ) := by
    rw [coverMgf, ← integral_complex_ofReal]; simp
  rw [e, show ((t + (0 : ℝ) * Complex.I) * (b : ℝ) : ℂ) = (t * b : ℝ) by simp, bareTransform_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (coverMgf_nonneg ..), Real.norm_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)] at c
  refine le_ru' (c.trans ?_)
  rw [Rat.cast_add, Rat.cast_mul]
  have b0 : (0 : ℝ) ≤ b := Rat.cast_nonneg.2 (by linarith [hb.1])
  exact add_le_add_left (mul_le_mul_of_nonneg_left (bare_le ⟨ha.1, by omega⟩ (mul_nonneg t0 b0) hz o) (Rat.cast_nonneg.2 f0)) _

/-! ## The terms below zero -/
theorem expUp_lt_one {x : ℚ} (h : x ≤ -1 / 2) : expUp x < 1 := by
  have s : 1 + -x / 4096 ≤ series (-x / 4096) := by
    have p : 0 ≤ -x / 4096 := by linarith
    rw [series, sum_range_succ', sum_range_succ']
    have : 0 ≤ ∑ i ∈ range 10, (-x / 4096) ^ (i + 1 + 1) / ((i + 1 + 1).factorial : ℚ) := sum_nonneg fun i _ => by positivity
    simp only [zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  have f : 1 + 1 / 16384 ≤ (⌊series (-x / 4096) * 2 ^ 64⌋ : ℚ) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Int.lt_floor_add_one (series (-x / 4096) * 2 ^ 64)]
  have l : 1 + (4096 : ℕ) * (1 / 16384) ≤ expLo (-x) :=
    (one_add_mul_le_pow (by norm_num) 4096).trans (pow_le_pow_left₀ (by norm_num) f 4096)
  have i : (expLo (-x))⁻¹ ≤ 4 / 5 := inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) l)
  rw [expUp, if_neg (by linarith), ru, Rat.mkRat_eq_div, div_lt_one (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  refine (Int.ceil_lt_add_one _).trans_le ?_
  have : (5 : ℚ) ≤ 3 ^ 330 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 2 ≤ 330 by norm_num))
  generalize (3 : ℚ) ^ 330 = N at *
  nlinarith
theorem sum_getD {f : ℕ → ℚ} {n : ℕ} {l : List ℕ} (h : l.length = n) : (l.map f).sum = ∑ i : Fin n, f (l.getD i 0) := by
  subst h
  rw [← Fin.sum_univ_fun_getElem]
  simp
theorem le_lowUp {t : ℚ} (ht : 2 < t ∧ t ≤ 100) : lowTransform t ≤ lowUp t := by
  have t2 : (2 : ℝ) < t := by exact_mod_cast ht.1
  have x : (1 - t) * lnLo ≤ -1 / 2 := by rw [lnLo]; linarith [ht.1]
  have r1 : (expUp ((1 - t) * lnLo) : ℝ) < 1 := by exact_mod_cast expUp_lt_one x
  have r : (2 : ℝ) ^ (1 - t : ℝ) ≤ expUp ((1 - t) * lnLo) := by
    rw [rpow_def_of_pos two_pos]
    exact exp_le_expUp (by push_cast; nlinarith [log_two_mem.1]) (by linarith)
  have s : ∑ J, exp (t * combTable J) ≤ ((combIntegers.map fun n : ℕ => expUp (t * (n * lnHi / (3 * 2 ^ 37)))).sum : ℚ) := by
    rw [sum_getD (n := 128) rfl, Rat.cast_sum]
    refine sum_le_sum fun J _ => exp_le_expUp ?_ ?_
    · rw [combTable, unit, ← mul_div_assoc]; push_cast; gcongr; exact log_two_mem.2
    · have : (combIntegers.getD J 0 : ℚ) ≤ 3 * 2 ^ 37 := by
        exact_mod_cast (by decide +kernel : ∀ J : Fin 128, combIntegers.getD J 0 ≤ 3 * 2 ^ 37) J
      have n0 : (0 : ℚ) ≤ combIntegers.getD J 0 := Nat.cast_nonneg _
      rw [lnHi]
      nlinarith [ht.1, ht.2]
  rw [lowUp, forceQ_eq, lowTransform]
  refine le_ru' ?_
  have p : (0 : ℝ) < 2 ^ (1 - t : ℝ) := by positivity
  have s0 : 0 ≤ ∑ J, exp (t * combTable J) := sum_nonneg fun _ _ => (exp_pos _).le
  generalize expUp ((1 - t) * lnLo) = u at *
  generalize (combIntegers.map fun n : ℕ => expUp (t * (n * lnHi / (3 * 2 ^ 37)))).sum = v at *
  push_cast
  have : 0 < 1 - (u : ℝ) := by linarith
  have : 0 < 1 - (2 : ℝ) ^ (1 - t : ℝ) := by linarith
  have := s0.trans s
  have := p.le.trans r
  gcongr

/-! ## One row -/
theorem measurable_bareTransform : Measurable bareTransform :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : ℂ × ℝ => Complex.exp (p.1 * p.2)) (ν := bare)
    (Continuous.stronglyMeasurable (by fun_prop))).measurable
/-- The integral on the vertical line, after the change of scale by `b`. -/
theorem line_le {b t η : ℚ} {a : ℕ} {V : ℝ} (n : ℕ) (hb : 0.08 ≤ b ∧ b ≤ 0.17) (ha : a ≤ 972) (ht : (a : ℚ) / 243 / b = t) (η0 : 0 < η)
    (hV : η * b ^ 2 ≤ V) :
    ∫ w in Set.Ioi (0 : ℝ), exp (-(√V * w) ^ 2 / 2) * ‖∫ y : ℝ, Complex.exp (((t : ℝ) + w * Complex.I) * y) ∂cover b‖ ^ n ≤
      (∫ x in Set.Ioi (0 : ℝ), exp (-(η * x ^ 2) / 2) *
        (factorUp b (a / 243) * ‖bareTransform (a / 243 + x * Complex.I)‖ + rareUp b (a / 243)) ^ n) / b := by
  have b0 : (0 : ℝ) < b := Rat.cast_pos.2 (by linarith [hb.1])
  have η0 : (0 : ℝ) < η := Rat.cast_pos.2 η0
  have e : (t : ℝ) * b = a / 243 := by rw [← ht]; push_cast; exact div_mul_cancel₀ _ b0.ne'
  have a4 : (a / 243 : ℚ) ≤ 4 := by
    have : (a : ℚ) ≤ 972 := by exact_mod_cast ha
    linarith
  have c := cover_transform (z := a / 243) (t := t) hb a4 (by rw [← ht]; push_cast; positivity) (by push_cast; exact e.le)
  have α0 : (0 : ℝ) ≤ factorUp b (a / 243) := Rat.cast_nonneg.2 (c 0).2.1
  have e0 : (0 : ℝ) ≤ rareUp b (a / 243) := Rat.cast_nonneg.2 (c 0).2.2
  replace c w := (c w).1
  generalize (factorUp b (a / 243) : ℝ) = α at *
  generalize (rareUp b (a / 243) : ℝ) = r at *
  have s := integral_comp_mul_left_Ioi (fun x : ℝ => exp (-(η * x ^ 2) / 2) * (α * ‖bareTransform (a / 243 + x * Complex.I)‖ + r) ^ n) 0 b0
  rw [mul_zero, smul_eq_mul, ← div_eq_inv_mul] at s
  rw [← s]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (Integrable.integrableOn ?_) (.of_forall fun w => ?_)
  · have := measurable_bareTransform
    refine ((integrable_exp_neg_mul_sq (b := η * b ^ 2 / 2) (by positivity)).mul_const
      ((α * ∫ y, exp (a / 243 * y) ∂bare + r) ^ n)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun w => ?_)
    have := norm_transform bare (a / 243) (b * w)
    rw [Real.norm_of_nonneg (by positivity), show -((η : ℝ) * (b * w) ^ 2) / 2 = -(η * b ^ 2 / 2) * w ^ 2 by ring]
    gcongr
    simpa only [bareTransform, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] using this
  · have V0 : 0 ≤ V := le_trans (by positivity) hV
    have z : ((t : ℝ) + w * Complex.I) * (b : ℝ) = a / 243 + (b * w : ℝ) * Complex.I := by
      have := congrArg Complex.ofReal e
      push_cast at this ⊢
      linear_combination this
    refine mul_le_mul (exp_le_exp.2 ?_) (pow_le_pow_left₀ (norm_nonneg _) (z ▸ c w) n) (by positivity) (exp_pos _).le
    rw [mul_pow, sq_sqrt V0]
    linarith [mul_le_mul_of_nonneg_right hV (sq_nonneg w)]

theorem row_ranges : ∀ ρ ∈ rows, 0.088 ≤ lowB ρ ∧ lowB ρ ≤ topB ρ ∧ topB ρ ≤ 0.157 ∧ ρ.m ≤ 7 ∧ ρ.T ≤ 20 ∧ ρ.level ≤ 600 := by
  decide +kernel
theorem spread_mem {ρ : Row} (hρ : ρ ∈ rows) (h : ℕ) : (h * lowB ρ ^ 2 : ℝ) ≤ spread ρ h ∧ spread ρ h ≤ topV ρ h := by
  obtain ⟨B1, B2⟩ : (lowB ρ : ℝ) ≤ ρ.B ∧ ρ.B ≤ topB ρ := B_mem hρ
  have l : (0 : ℝ) ≤ lowB ρ := Rat.cast_nonneg.2 (by linarith [(row_ranges ρ hρ).1])
  have u : unit ^ 2 ≤ (1.7 / 10 ^ 12) ^ 2 := pow_le_pow_left₀ unit_pos.le (by linarith [unit_mem.2]) 2
  rw [spread, topV, Prem.s2]
  push_cast
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ h.cast_nonneg
  · linarith [pow_le_pow_left₀ l B1 2, sq_nonneg unit]
  · linarith [pow_le_pow_left₀ (l.trans B1) B2 2]
theorem tilt_le {x y M : ℝ} {q m : ℚ} {n : ℕ} (h : x + n * y ≤ q) (hq : q ≤ 4096) (M0 : 0 ≤ M) (hM : M ≤ m) :
    exp x * (exp y * M) ^ n ≤ expUp q * m ^ n := by
  rw [mul_pow, ← exp_nat_mul, ← mul_assoc, ← exp_add]
  exact mul_le_mul (exp_le_expUp h hq) (pow_le_pow_left₀ M0 hM n) (pow_nonneg M0 n) ((exp_pos _).le.trans (exp_le_expUp h hq))
theorem low_shape {E L I u l J t : ℝ} (E0 : 0 ≤ E) (hE : E ≤ u) (L0 : 0 ≤ L) (hL : L ≤ l) (I0 : 0 ≤ I) (hI : I ≤ J) (t0 : 0 < t) :
    E * L / t / π * I ≤ u * l / t / 3.141592 * J := by
  have := E0.trans hE; have := L0.trans hL
  gcongr
  exact pi_gt_d6.le
theorem join_three {x y z : ℝ} {p q r : ℚ} (c : (1 + 2⁻¹ ^ 150) * (p + q + r) ≤ 0.2735 / 2 ^ 72) (hx : x ≤ p) (hy : y ≤ q) (hz : z ≤ r) :
    (1 + 2⁻¹ ^ 150) * (x + y + z) ≤ 0.2735 / 2 ^ 72 :=
  (mul_le_mul_of_nonneg_left (add_le_add_three hx hy hz) (by positivity)).trans (cast_le' c (by push_cast; rfl) (by push_cast; rfl))
theorem join_two {x y : ℝ} {p q r : ℚ} (c : 1.001 * (p + q) * r ≤ 2⁻¹ ^ 212) (hx : x ≤ p * r) (hy : y ≤ q * r) :
    1.001 * (x + y) ≤ 2⁻¹ ^ 212 :=
  (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)).trans (cast_le' c (by push_cast; ring) (by push_cast; rfl))
/-- The exponents at a tilt `x`: their real values against the rational ones, and the sizes of the rational ones. -/
theorem tilt_facts {ρ : Row} (hρ : ρ ∈ rows) {h : ℕ} (hm : h ≤ ρ.m) {x : ℚ} (hx : 1 ≤ x ∧ x ≤ 45) :
    (spread ρ h * (x ^ 2 - x) ≤ topV ρ h * (x ^ 2 - x) ∧ spread ρ h * (x ^ 2 + x) ≤ topV ρ h * (x ^ 2 + x) ∧
      ((ρ.T - h : ℕ) * (x * lowB ρ ^ 2) : ℝ) ≤ (ρ.T - h : ℕ) * (x * ρ.B ^ 2) ∧ (ρ.T - h : ℕ) * (x * ρ.B ^ 2) ≤ (ρ.T - h : ℕ) * (x * topB ρ ^ 2)) ∧
    topV ρ h * (x ^ 2 - x) ≤ 600 ∧ topV ρ h * (x ^ 2 + x) ≤ 600 ∧ 0 ≤ (ρ.T - h : ℕ) * (x * lowB ρ ^ 2) ∧
      (ρ.T - h : ℕ) * (x * topB ρ ^ 2) ≤ 30 ∧ 0 ≤ x * ρ.level ∧ x * ρ.level ≤ 27000 ∧ 0 ≤ x * (ρ.chain * lnLo) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := row_ranges ρ hρ
  obtain ⟨B1, B2⟩ : (lowB ρ : ℝ) ≤ ρ.B ∧ ρ.B ≤ topB ρ := B_mem hρ
  have l : (0 : ℝ) ≤ lowB ρ := Rat.cast_nonneg.2 (by linarith)
  have x1 : (1 : ℝ) ≤ x := by exact_mod_cast hx.1
  have x0 : 0 ≤ x := by linarith [hx.1]
  have lB : 0 ≤ ρ.B := l.trans B1
  have h7 : (h : ℚ) ≤ 7 := by exact_mod_cast hm.trans r4
  have n20 : ((ρ.T - h : ℕ) : ℚ) ≤ 20 := by exact_mod_cast (Nat.sub_le ..).trans r5
  have Λ : (ρ.level : ℚ) ≤ 600 := by exact_mod_cast r6
  have q : topB ρ ^ 2 ≤ 0.157 ^ 2 := pow_le_pow_left₀ (by linarith) r3 2
  have v : topV ρ h ≤ 1 / 4 := (mul_le_mul h7 (show _ ≤ 1 / 28 by linarith) (by positivity) (by norm_num)).trans (by norm_num)
  have s : x ^ 2 ≤ 45 ^ 2 := pow_le_pow_left₀ x0 hx.2 2
  refine ⟨⟨mul_le_mul_of_nonneg_right (spread_mem hρ h).2 (by nlinarith), mul_le_mul_of_nonneg_right (spread_mem hρ h).2 (by positivity),
    by gcongr, by gcongr⟩, ?_, ?_, by positivity, ?_, by positivity, by nlinarith [hx.2], by unfold lnLo; positivity⟩
  · exact (mul_le_mul_of_nonneg_right v (by nlinarith [hx.1])).trans (by linarith)
  · exact (mul_le_mul_of_nonneg_right v (by positivity)).trans (by linarith [hx.2])
  · exact (mul_le_mul n20 (mul_le_mul hx.2 q (by positivity) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)

theorem rowCheck_sound {ρ : Row} (h : ρ ∈ rows) {a : ℕ} {E : ℚ} (c : rowCheck ρ a E = true) :
    ∃ b t lam s : ℝ, 4101 / 4096 * ρ.B ≤ b ∧ 1 < t ∧ 0 ≤ lam ∧ 0 ≤ s ∧ s ≤ 100 ∧ ∀ h, 1 ≤ h → h ≤ ρ.m →
    (1 + 2⁻¹ ^ 150) * (lowPart ρ h b t + cutPart ρ h b + highPart ρ h b lam) ≤ 0.2735 / 2 ^ 72 ∧ wrapPart ρ h b s ≤ 2⁻¹ ^ 212 := by
  simp only [rowCheck, rowWith, forceL_eq, forceQ_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, -Nat.reducePow] at c
  obtain ⟨⟨a1, a2, hE, t2, o1, o2, -⟩, c⟩ := c
  obtain ⟨r1, r2, r3, r4, -, -⟩ := row_ranges ρ h
  have eb : scaleB ρ = 4101 / 4096 * topB ρ := rfl
  generalize scaleB ρ = b at *
  generalize ht : (a : ℚ) / 243 / b = t at *
  generalize hs : 3 / b = s at *
  have hb : 0.08 ≤ b ∧ b ≤ 0.17 := by constructor <;> linarith
  have b0 : 0 < b := by linarith
  have b0' : (0 : ℝ) < b := Rat.cast_pos.2 b0
  have a3 : (a : ℚ) ≤ 870 := by exact_mod_cast a2
  have t45 : t ≤ 45 := by rw [← ht, div_le_iff₀ b0]; linarith
  have s1 : 1 ≤ s := by rw [← hs, le_div_iff₀ b0]; linarith
  have s45 : s ≤ 45 := by rw [← hs, div_le_iff₀ b0]; linarith
  have t1 : (2 : ℝ) < t := by exact_mod_cast t2
  have s0 : (1 : ℝ) ≤ s := by exact_mod_cast s1
  have et : (t : ℝ) * b = a / 243 := by rw [← ht]; push_cast; exact div_mul_cancel₀ _ b0'.ne'
  have es : (s : ℝ) * b = (729 : ℕ) / 243 := by rw [← hs]; push_cast; rw [div_mul_cancel₀ _ b0'.ne']; norm_num
  have mt := le_coverUp hb ⟨by omega, by omega⟩ (by linarith) et.le (.inl et)
  have ms := le_coverUp hb ⟨by omega, by omega⟩ (by linarith) es.le (.inl es)
  have m1 : coverMgf b 1 ≤ coverUp coefs b ⌈243 * b⌉.toNat := by
    have p : 0 < ⌈243 * b⌉ := Int.ceil_pos.2 (by linarith)
    have e : 243 * b ≤ (⌈243 * b⌉.toNat : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg p.le]; exact Int.le_ceil _
    have e := (Rat.cast_le (K := ℝ)).2 e
    exact le_coverUp hb ⟨by omega, by omega⟩ zero_le_one (by push_cast at e; linarith) (.inr o2)
  refine ⟨b, t, t, s, ?_, by linarith, by linarith, by linarith, by exact_mod_cast s45.trans (by norm_num), fun k k1 km => ?_⟩
  · rw [eb]; push_cast; exact mul_le_mul_of_nonneg_left (B_mem h).2 (by norm_num)
  obtain ⟨c1, c2⟩ := c k (List.mem_range'_1.2 ⟨k1, by omega⟩)
  clear c
  obtain ⟨⟨p1, p2, p3, p4⟩, p5, p6, p7, p8, p9, p10, p11⟩ := tilt_facts h km (x := t) ⟨by linarith, t45⟩
  obtain ⟨⟨q1, q2, q3, q4⟩, q5, q6, q7, q8, -⟩ := tilt_facts h km (x := s) ⟨s1, s45⟩
  obtain ⟨⟨-, -, u3, -⟩, -, -, u7, -, u9, -⟩ := tilt_facts h km (x := 1) (by norm_num)
  refine ⟨join_three c1 ?_ ?_ ?_, join_two c2 ?_ ?_⟩
  · have k0 : (1 : ℚ) ≤ k := by exact_mod_cast k1
    have k7 : (k : ℚ) ≤ 7 := by exact_mod_cast km.trans r4
    have l0 : 0 < lowB ρ := by linarith
    have η0 : 0 < k * lowB ρ ^ 2 / b ^ 2 := by positivity
    obtain ⟨-, α0, e0⟩ := cover_transform (z := a / 243) (t := 0) hb (by linarith) le_rfl (by rw [zero_mul]; positivity) 0
    have cells := cells_spec (n := ρ.T - k) (m := coverUp coefs b a) ⟨a1, a2⟩ hE α0 e0 ⟨η0, by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ l0.le (show lowB ρ ≤ b by linarith) 2]⟩ (le_ru _)
    have line := line_le (V := spread ρ k) (ρ.T - k) hb (by omega) ht η0 (by
      push_cast; rw [div_mul_cancel₀ _ (by positivity)]; exact (spread_mem h k).1)
    rw [lowPart, Rat.cast_mul, Rat.cast_div, Rat.cast_div, Rat.cast_mul, Rat.cast_div _ b, Rat.cast_ofScientific]
    exact low_shape (exp_pos _).le (exp_le_expUp (by push_cast; linarith) (by linarith)) (lowTransform_nonneg (by linarith))
      (le_lowUp ⟨t2, by linarith⟩) (integral_nonneg fun _ => by positivity) (line.trans (div_le_div_of_nonneg_right cells b0'.le))
      (by linarith)
  · simp only [cutPart, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_ofScientific]
    rw [mul_assoc, mul_assoc _ _ (_ ^ (ρ.T - k))]
    exact mul_le_mul_of_nonneg_left (tilt_le (by push_cast at u3 ⊢; linarith) (by linarith) (coverMgf_nonneg ..) m1) (by positivity)
  · simp only [highPart, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
    rw [mul_assoc, mul_assoc _ _ (_ ^ (ρ.T - k))]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_two_mem.1 ρ.chain.cast_nonneg) (show (0 : ℝ) ≤ t by linarith)
    exact mul_le_mul_of_nonneg_left (tilt_le (by push_cast; linarith) (by linarith) (coverMgf_nonneg ..) mt) (by positivity)
  · rw [Rat.cast_pow]
    exact tilt_le (by push_cast; linarith) (by linarith) (coverMgf_nonneg ..) ms
  · rw [Rat.cast_pow]
    exact tilt_le (by push_cast; linarith) (by linarith) (coverMgf_nonneg ..) ms

end Glaze.Game.Qty
