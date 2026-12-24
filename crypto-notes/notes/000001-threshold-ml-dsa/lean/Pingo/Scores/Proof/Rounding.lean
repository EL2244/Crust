import Pingo.Scores.Statement.Rounding
import JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra

/-! # The dither and the rounding to the grid -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Common Glaze JointTest JointTest.Proof Pingo.Coin
open scoped ENNReal RealInnerProductSpace

theorem delta_pos : 0 < delta := div_pos (log_pos one_lt_two) (by norm_num)
theorem delta_mem : 0.0027076 < delta ∧ delta < 0.0027077 := by
  have := log_two_gt_d9; have := log_two_lt_d9
  unfold delta; constructor <;> linarith
theorem expm1_pos : 0 < exp delta - 1 := sub_pos.2 (one_lt_exp_iff.2 delta_pos)

theorem even_prob {a b : ℝ} (h : a < b) : IsProbabilityMeasure (even a b) :=
  cond_isProbabilityMeasure_of_finite (by simpa using h) (by simp)
instance : IsProbabilityMeasure (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)) := even_prob (by norm_num)
instance : IsProbabilityMeasure (even 0 1) := even_prob one_pos
instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

theorem up_mono : Monotone up := fun x y h =>
  div_le_div_of_nonneg_right (sub_le_sub_right (exp_le_exp.2 (mul_le_mul_of_nonneg_left h delta_pos.le)) 1) expm1_pos.le
theorem up_zero : up 0 = 0 := by simp [up]
theorem up_one : up 1 = 1 := by rw [up, mul_one, div_self expm1_pos.ne']

theorem measurable_up : Measurable up := by unfold up; fun_prop
theorem measurable_toGrid : Measurable fun p : ℝ × ℝ => toGrid p.1 p.2 := by
  unfold toGrid
  exact measurable_fst.floor.add (Measurable.ite
    (measurableSet_lt measurable_snd (measurable_up.comp (measurable_fract.comp measurable_fst))) measurable_const
    measurable_const)
theorem measurable_score : Measurable fun p : ℝ × (ℝ × ℝ) × ℝ => score p.1 p.2 := by
  unfold score nu
  exact measurable_toGrid.comp (f := fun p : ℝ × (ℝ × ℝ) × ℝ => (p.1 / delta + (p.2.1.1 + p.2.1.2 - offset), p.2.2))
    (by fun_prop)
theorem measurable_score_right (θ : ℝ) : Measurable (score θ) := measurable_score.comp measurable_prodMk_left

theorem scoreLaw_apply (θ : ℝ) (n : ℤ) : scoreLaw θ n = ∫⁻ x, (pure (score θ x) : PMF ℤ) n ∂coins :=
  mix_apply _ (measurable_pure (measurable_score_right θ)) n
theorem measurable_scoreLaw (n : ℤ) : Measurable fun θ => scoreLaw θ n := by
  simp only [scoreLaw_apply]
  exact (measurable_pure measurable_score n).lintegral_prod_right'
theorem mean_scoreLaw (θ : ℝ) (φ : ℤ → ℝ≥0∞) : mean (scoreLaw θ) φ = ∫⁻ x, φ (score θ x) ∂coins := by
  rw [scoreLaw, mean_mix _ (measurable_pure (measurable_score_right θ))]
  simp only [mean_pure']

/-- The coin of the rounding keeps the mean of the exponential. -/
theorem lintegral_toGrid (Y : ℝ) : ∫⁻ w, .ofReal (exp (delta * toGrid Y w)) ∂even 0 1 = .ofReal (exp (delta * Y)) := by
  set u := up (Int.fract Y) with hu
  have u0 : 0 ≤ u := up_zero ▸ up_mono (Int.fract_nonneg Y)
  have u1 : u ≤ 1 := up_one ▸ up_mono (Int.fract_lt_one Y).le
  have e : ∀ w, ENNReal.ofReal (exp (delta * toGrid Y w)) = .ofReal (exp (delta * ⌊Y⌋)) +
      (Set.Iio u).indicator (fun _ => ENNReal.ofReal (exp (delta * ⌊Y⌋) * (exp delta - 1))) w := fun w => by
    rw [toGrid, Set.indicator_apply]
    by_cases h : w < u
    · rw [if_pos h, if_pos (show w ∈ Set.Iio u from h),
        ← ENNReal.ofReal_add (exp_pos _).le (mul_pos (exp_pos _) expm1_pos).le]
      congr 1; push_cast; rw [mul_add, mul_one, exp_add]; ring
    · rw [if_neg h, if_neg (show w ∉ Set.Iio u from h)]; simp
  have m : even 0 1 (Set.Iio u) = .ofReal u := by
    rw [even, cond_apply measurableSet_Ico, Set.Ico_inter_Iio, min_eq_right u1]; simp
  simp only [e]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator measurableSet_Iio,
    setLIntegral_const, m, ← ENNReal.ofReal_mul (mul_pos (exp_pos _) expm1_pos).le,
    ← ENNReal.ofReal_add (exp_pos _).le (mul_nonneg (mul_pos (exp_pos _) expm1_pos).le u0), hu, up, mul_assoc,
    mul_div_cancel₀ _ expm1_pos.ne']
  congr 1
  rw [mul_sub, mul_one, add_sub_cancel, ← exp_add, ← mul_add, Int.floor_add_fract]

theorem lintegral_even_exp : ∫⁻ x, .ofReal (exp (delta * x)) ∂even (-2⁻¹ ^ 11) (2⁻¹ ^ 11) =
    .ofReal (sinh (2⁻¹ ^ 11 * delta) / (2⁻¹ ^ 11 * delta)) := by
  have d := delta_pos
  have c : Continuous fun x => exp (delta * x) := by fun_prop
  have le : (-2⁻¹ ^ 11 : ℝ) ≤ 2⁻¹ ^ 11 := by norm_num
  rw [even, ProbabilityTheory.cond, lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal
    (c.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) (.of_forall fun _ => (exp_pos _).le),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_comp_mul_left (fun x => exp x) d.ne', integral_exp, Real.volume_Ico,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num), sinh_eq]
  congr 1
  rw [mul_neg, mul_comm delta, smul_eq_mul]
  field_simp
  ring

/-- `sinh x / x` is `1 + x²/6` up to `x⁴/100`. -/
theorem sinh_div {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : |sinh x / x - (1 + x ^ 2 / 6)| ≤ x ^ 4 / 100 := by
  have a := Real.exp_bound (x := x) (by rwa [abs_of_pos h0]) (n := 5) (by norm_num)
  have b := Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_pos h0]) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, abs_neg, abs_of_pos h0] at a b
  norm_num at a b
  have a := abs_le.1 a; have b := abs_le.1 b
  have e : sinh x / x - (1 + x ^ 2 / 6) = (sinh x - (x + x ^ 3 / 6)) / x := by field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, sinh_eq, abs_le]
  constructor <;> nlinarith

theorem offset_mem : 2.1e-10 < offset ∧ offset < 2.2e-10 := by
  obtain ⟨d0, d1⟩ := delta_mem
  set t := 2⁻¹ ^ 11 * delta with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 1000 := by rw [ht]; norm_num; linarith
  have s := abs_le.1 (sinh_div t0 (by linarith))
  set z := sinh t / t
  have t2 : t ^ 2 ≤ 1 / 10 ^ 6 := by nlinarith
  have t4 : t ^ 4 ≤ t ^ 2 / 10 ^ 6 := by nlinarith [sq_nonneg t]
  have z0 : 0 < z := by nlinarith [sq_nonneg t]
  have hi : log z ≤ 0.167 * t ^ 2 := by nlinarith [log_le_sub_one_of_pos z0]
  have lo : 0.166 * t ^ 2 ≤ log z := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos z0)
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ z0]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have e : t ^ 2 = delta * delta / 2 ^ 22 := by rw [ht]; ring
  rw [offset, div_mul_eq_mul_div, lt_div_iff₀ delta_pos, div_lt_iff₀ delta_pos]
  change _ < 2 * log z ∧ 2 * log z < _
  constructor <;> nlinarith

theorem lintegral_nu : ∫⁻ x, .ofReal (exp (delta * nu x)) ∂(even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)).prod (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)) = 1 := by
  have d := delta_pos
  have z : 0 < sinh (2⁻¹ ^ 11 * delta) / (2⁻¹ ^ 11 * delta) := div_pos (sinh_pos_iff.2 (by positivity)) (by positivity)
  have e : ∀ x : ℝ × ℝ, ENNReal.ofReal (exp (delta * nu x)) =
      .ofReal (exp (-(delta * offset))) * (.ofReal (exp (delta * x.1)) * .ofReal (exp (delta * x.2))) := fun x => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, nu]
    congr 2; ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_mul (f := fun x => ENNReal.ofReal (exp (delta * x)))
    (g := fun x => ENNReal.ofReal (exp (delta * x))) (by fun_prop) (by fun_prop), lintegral_even_exp,
    ← ENNReal.ofReal_mul z.le, ← ENNReal.ofReal_mul (exp_pos _).le, offset, ← mul_assoc delta, mul_div_cancel₀ _ d.ne', exp_neg,
    two_mul, exp_add, exp_log z, inv_mul_cancel₀ (mul_pos z z).ne', ENNReal.ofReal_one]

theorem measurable_nu : Measurable nu := by unfold nu; fun_prop

theorem dither : Dither := by
  refine ⟨?_, ?_, ?_⟩
  · have m : Measurable fun x : (ℝ × ℝ) × ℝ => exp (delta * nu x.1) := ((measurable_nu.comp measurable_fst).const_mul _).exp
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) m.aestronglyMeasurable, coins,
      lintegral_prod _ m.ennreal_ofReal.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one, lintegral_nu, ENNReal.toReal_one]
  · refine lt_trans ?_ offset_mem.1
    have a : (2 : ℝ) ^ (-0.2 : ℝ) ≤ 0.9 := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
      rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-0.2 : ℝ) * (5 : ℕ) = -1 by norm_num, rpow_neg_one]; norm_num
    rw [show (-32.2 : ℝ) = -0.2 + -(32 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two (32 : ℕ), rpow_natCast]
    calc _ ≤ 0.9 * ((2 : ℝ) ^ 32)⁻¹ := by gcongr
      _ < _ := by norm_num
  · exact offset_mem.2.trans (by norm_num)

theorem lintegral_score (θ : ℝ) : ∫⁻ x, .ofReal (exp (delta * score θ x)) ∂coins = .ofReal (exp θ) := by
  have m : Measurable fun x => ENNReal.ofReal (exp (delta * score θ x)) :=
    (Measurable.of_discrete (f := fun n : ℤ => ENNReal.ofReal (exp (delta * n)))).comp (measurable_score_right θ)
  rw [coins, lintegral_prod _ m.aemeasurable]
  simp only [score, lintegral_toGrid, mul_add, mul_div_cancel₀ _ delta_pos.ne', exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul _ ((measurable_nu.const_mul _).exp.ennreal_ofReal), lintegral_nu, mul_one]

theorem mean_score (θ : ℝ) : mean (scoreLaw θ) (fun n => .ofReal (exp (delta * n))) = .ofReal (exp θ) := by
  rw [mean_scoreLaw, lintegral_score]

theorem toGrid_near (Y w : ℝ) : |toGrid Y w - Y| ≤ 1 := by
  have := Int.floor_le Y; have := Int.lt_floor_add_one Y
  rw [toGrid, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem toGrid_mono (w : ℝ) : Monotone (toGrid · w) := fun Y Y' h => by
  rcases (Int.floor_mono h).eq_or_lt with e | l
  · have f : Int.fract Y ≤ Int.fract Y' := by unfold Int.fract; rw [e]; linarith
    simp only [toGrid, e]
    split_ifs with a b
    exacts [le_rfl, absurd (a.trans_le (up_mono f)) b, by omega, le_rfl]
  · simp only [toGrid]; split_ifs <;> omega

theorem score_near (θ : ℝ) (x : (ℝ × ℝ) × ℝ) (h1 : |x.1.1| ≤ 2⁻¹ ^ 11) (h2 : |x.1.2| ≤ 2⁻¹ ^ 11) :
    |delta * score θ x - θ| < 1.001 * delta := by
  have a := abs_le.1 (toGrid_near (θ / delta + nu x.1) x.2)
  have e : delta * score θ x - θ = (score θ x - θ / delta) * delta := by field_simp [delta_pos.ne']
  rw [e, abs_mul, abs_of_pos delta_pos]
  refine mul_lt_mul_of_pos_right ?_ delta_pos
  have := abs_le.1 h1; have := abs_le.1 h2; have := offset_mem
  rw [score, abs_lt]
  unfold nu at a ⊢
  norm_num at *
  constructor <;> linarith

theorem ae_coins : ∀ᵐ x ∂coins, |x.1.1| ≤ 2⁻¹ ^ 11 ∧ |x.1.2| ≤ 2⁻¹ ^ 11 := by
  have a : ∀ᵐ x ∂even (-2⁻¹ ^ 11) (2⁻¹ ^ 11), |x| ≤ 2⁻¹ ^ 11 :=
    ae_cond_of_forall_mem measurableSet_Ico fun x hx => abs_le.2 ⟨hx.1, hx.2.le⟩
  have f := (measurePreserving_fst (μ := (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)).prod (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11))) (ν := even 0 1))
  exact ((measurePreserving_fst.comp f).quasiMeasurePreserving.ae a).and
    ((measurePreserving_snd.comp f).quasiMeasurePreserving.ae a)

theorem rounding : Rounding := fun θ => by
  refine ⟨score_near θ, fun n hn => ?_, mean_score θ, fun x θ' h => toGrid_mono _ ?_⟩
  · by_contra c
    refine hn ?_
    rw [scoreLaw_apply, ← lintegral_zero (μ := coins)]
    refine lintegral_congr_ae (ae_coins.mono fun x hx => ?_)
    exact PMF.pure_apply_of_ne _ _ fun e => c (e ▸ score_near θ x hx.1 hx.2)
  · exact add_le_add_left (div_le_div_of_nonneg_right h delta_pos.le) _

/-! ## The distribution of a score -/
variable {d m : ℕ} (P : Party d m)

theorem norm_key_sq (h : ‖P.kc‖ ≤ P.len) : ‖P.key‖ ^ 2 = P.len ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec]
  simp only [Party.key, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hkc : ‖P.kc‖ ^ 2 = ∑ i, WithLp.ofLp P.kc i * WithLp.ofLp P.kc i := by
    rw [← real_inner_self_eq_norm_sq, inner_vec]; rfl
  have hpad : P.pad * P.pad = P.len ^ 2 - ‖P.kc‖ ^ 2 := by
    rw [Party.pad, Real.mul_self_sqrt]
    nlinarith [norm_nonneg P.kc]
  rw [hpad, ← hkc]; ring

theorem measurable_padded : Measurable P.padded := by unfold Party.padded; fun_prop

theorem map_padded (h : ‖P.kc‖ ≤ P.len) :
    (stdGaussian (Vec (m + 1))).map P.padded = gaussianReal (-P.len ^ 2 / 2) (P.len ^ 2).toNNReal := by
  have e : P.padded = (fun x => -P.len ^ 2 / 2 - x) ∘ innerSL ℝ P.key := funext fun g => by
    simp only [Party.padded, Function.comp, innerSL_apply_apply]; ring
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, norm_key_sq P h, gaussianReal_map_const_sub, sub_zero]

theorem mix_padded (h : ‖P.kc‖ ≤ P.len) : mix (stdGaussian (Vec (m + 1))) (fun g => scoreLaw (P.padded g)) = pi1 P.len := by
  rw [mix_map _ (measurable_padded P) measurable_scoreLaw, map_padded P h, pi1]

theorem pi1_eq (h : ‖P.kc‖ ≤ P.len) (n : ℤ) : pi1 P.len n = ∫⁻ g, scoreLaw (P.padded g) n ∂stdGaussian (Vec (m + 1)) := by
  rw [← mix_padded P h, mix_apply _ fun n => (measurable_scoreLaw n).comp (measurable_padded P)]

theorem mean_pi1 (B : ℝ) : mean (pi1 B) (fun n => .ofReal (exp (delta * n))) = 1 := by
  rw [pi1, mean_mix _ measurable_scoreLaw]
  simp only [mean_score]
  have i := integrable_exp_mul_gaussianReal (μ := -B ^ 2 / 2) (v := (B ^ 2).toNNReal) 1
  have v := congrFun (mgf_id_gaussianReal (μ := -B ^ 2 / 2) (v := (B ^ 2).toNNReal)) 1
  simp only [mgf, id, one_mul, Real.coe_toNNReal _ (sq_nonneg B)] at i v
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le), v,
    show -B ^ 2 / 2 * 1 + B ^ 2 * 1 ^ 2 / 2 = 0 by ring, exp_zero, ENNReal.ofReal_one]

theorem scoreLaw' : ScoreLaw := ⟨fun _ _ P h => mix_padded P h, mean_pi1⟩

end Pingo.Scores.Proof
