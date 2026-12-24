import LowerBounds.Reject.Hidden.Proof.Numbers
import LowerBounds.Reject.Hidden.Proof.Torus
/-! # The plain cut, a pattern of stripes, and a control -/
noncomputable section
namespace LowerBounds.Reject.Hidden.Witness
open MeasureTheory ProbabilityTheory Real Set
open Gauss (hell phi)
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} (v : Space d) (hv : ‖v‖ = 1)

include hv in
theorem lintegral_proj {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g ⟪v, z⟫ ∂normal d = ∫⁻ x, g x ∂gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := normal d) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hv] at h
  simp only [one_pow, toNNReal_one] at h
  rw [← h, lintegral_map hg (innerSL ℝ v).continuous.measurable]; rfl

/-- The test that keeps as much as the target `g` allows at the factor `M`. -/
def under (B M : ℝ) (hM : 0 < M) (g : Space d → ℝ) (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z) : Test d where
  v := v
  unit := hv
  keep z := min 1 (g z / (M * tilt B ⟪v, z⟫))
  measurable := by unfold tilt; fun_prop
  chance z := ⟨le_min zero_le_one (div_nonneg (h0 z) (mul_pos hM (exp_pos _)).le), min_le_left _ _⟩

theorem kept {M t g : ℝ} (hM : 0 < M) (ht : 0 < t) : M * min 1 (g / (M * t)) * t = min (M * t) g := by
  rw [mul_right_comm, mul_min_of_nonneg _ _ (mul_pos hM ht).le, mul_one, mul_div_cancel₀ _ (mul_pos hM ht).ne']

/-- **Witness.** The plain cut aims at the centred normal, and its error is the deficit. So the bound is met as the width of
the noise falls to 0. -/
theorem cut_meets (B M : ℝ) (hM : 0 < M) :
    (under v hv B M hM (fun _ => 1) measurable_const fun _ => zero_le_one).error B M (fun _ => 1) = deficit B M := by
  rw [deficit, ← lintegral_proj v hv (by
    refine (Measurable.ite (measurableSet_lt ?_ measurable_const) ?_ measurable_const).ennreal_ofReal <;>
      simp only [tilt, hell] <;> fun_prop)]
  refine lintegral_congr fun z => congrArg _ ?_
  simp only [under, ENNReal.toReal_one]
  rw [kept hM (show 0 < tilt B _ from exp_pos _)]
  split_ifs with h
  · rw [min_eq_left h.le]; unfold hell; ring
  · rw [min_eq_right (not_lt.1 h)]; simp [hell]

/-- Stripes of period 0.0236 along `v`: the value 2 on half of each period, and 0 on the other half. -/
def stripes : Pattern d where
  m := 1
  dual _ := (1 / 0.0236 : ℝ) • v
  shape x := if x 0 - ⌈x 0⌉ + 1 ≤ 1 / 2 then 2 else 0
  measurable := Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  periodic x n := by simp only [Pi.add_apply, Int.ceil_add_intCast]; push_cast; rw [add_sub_add_right_eq_sub]
  mean_one := by
    have S : {x : Fin 1 → ℝ | ∀ j, x j ∈ Ioc 0 1} = pi univ fun _ => Ioc 0 1 := by ext; simp
    have T : MeasurableSet (pi univ fun _ : Fin 1 => Ioc (0 : ℝ) (1 / 2)) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    rw [S, setLIntegral_congr_fun (g := (pi univ fun _ : Fin 1 => Ioc (0 : ℝ) (1 / 2)).indicator fun _ => 2)
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x hx => ?_, lintegral_indicator T, setLIntegral_const,
      Measure.restrict_apply T, inter_eq_left.2 (pi_mono fun _ _ => Ioc_subset_Ioc_right (by norm_num)), volume_pi_Ioc]
    · rw [Fin.prod_univ_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · have h := hx 0 trivial
      have c : ⌈x 0⌉ = 1 := Int.ceil_eq_iff.2 ⟨by simpa using h.1, by simpa using h.2⟩
      simp [indicator, c, Fin.forall_fin_one, h.1]

include hv in
theorem stripes_narrow : (stripes v).m ≤ 2816 ∧ (stripes v).Narrow 0.1 :=
  ⟨by simp [stripes], fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h, fun _ => by
    simp only [stripes, norm_smul, hv, mul_one]; exact le_trans (by norm_num) (le_abs_self _)⟩

theorem measurable_val (P : Pattern d) : Measurable P.val :=
  P.measurable.comp (Measurable.of_eval fun j => (innerSL ℝ (P.dual j)).continuous.measurable)

include hv in
/-- **Witness at real sizes.** For the stripes, at the shift 0.0836, a test has an error under `2^-64` at `M = 5`. -/
theorem stripes_meet : ∃ t : Test d,
    t.error 0.0836 5 (mix (Measure.dirac ()) fun _ => stripes v) ≤ ENNReal.ofReal (1 / 2 ^ 64) := by
  set G := mix (Measure.dirac ()) fun _ : Unit => stripes v
  have eG : G = fun z => (stripes v).val z / blur (stripes v).val 1 0 := funext fun z => lintegral_dirac _ _
  have hZ := (patternMean_holds d (stripes v) 1 (1 / 10000) 0 (by norm_num) (by norm_num)
    (spread_le _ (stripes_narrow v hv).1 (stripes_narrow v hv).2 (by norm_num))).1
  have hG : ∀ z, (G z).toReal ≤ 2.003 := fun z => by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    have : (stripes v).val z ≤ ENNReal.ofReal 2 := by
      simp only [Pattern.val, stripes]; split_ifs <;> simp
    rw [eG]
    refine (ENNReal.div_le_div this hZ).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have mG : Measurable fun z => (G z).toReal := by
    rw [eG]; exact ((measurable_val _).div measurable_const).ennreal_toReal
  refine ⟨under v hv 0.0836 5 (by norm_num) _ mG fun _ => ENNReal.toReal_nonneg, ?_⟩
  have point : ∀ z, ENNReal.ofReal (hell (5 * min 1 ((G z).toReal / (5 * tilt 0.0836 ⟪v, z⟫)) * tilt 0.0836 ⟪v, z⟫) (G z).toReal) ≤
      (Iio (-10)).indicator (fun _ => ENNReal.ofReal 2.003) ⟪v, z⟫ := fun z => by
    rw [kept (by norm_num) (show 0 < tilt 0.0836 _ from exp_pos _)]
    by_cases hz : ⟪v, z⟫ ∈ Iio (-10 : ℝ)
    · rw [indicator_of_mem hz]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hG z))
      have a := sqrt_le_sqrt (min_le_right (5 * tilt 0.0836 ⟪v, z⟫) (G z).toReal)
      have b := sq_sqrt (ENNReal.toReal_nonneg (a := G z))
      have c := sqrt_nonneg (min (5 * tilt 0.0836 ⟪v, z⟫) (G z).toReal)
      unfold hell; nlinarith
    · have e : 0.42 ≤ tilt 0.0836 ⟪v, z⟫ := by
        have h1 : exp (0.16 - 1) ≤ tilt 0.0836 ⟪v, z⟫ := exp_le_exp.2 (by have : -10 ≤ ⟪v, z⟫ := not_lt.1 hz; nlinarith)
        rw [exp_sub, div_le_iff₀ (exp_pos _)] at h1
        have h0 : 0 ≤ tilt 0.0836 ⟪v, z⟫ := (exp_pos _).le
        nlinarith [add_one_le_exp (0.16 : ℝ), exp_one_lt_d9]
      rw [min_eq_right (by linarith [hG z])]; simp [hell]
  refine (lintegral_mono point).trans ?_
  rw [lintegral_proj v hv (measurable_const.indicator measurableSet_Iio), lintegral_indicator_const measurableSet_Iio]
  have sym : gaussianReal 0 1 (Iio (-10)) = gaussianReal 0 1 (Ioi 10) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1; ext y; simp
  refine (mul_le_mul_right (sym ▸ Gauss.tail_zero 10 (by norm_num)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : phi 10 ≤ 1 / 2.7 ^ 50 := by
    rw [Gauss.phi_eq, show (-10 ^ 2 / 2 : ℝ) = -((50 : ℕ) * 1) by norm_num, exp_neg, exp_nat_mul, one_div]
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [pi_gt_three])))).trans ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have l : phi 10 / Gauss.level 10 ≤ phi 10 := div_le_self (Gauss.phi_pos _).le (by norm_num [Gauss.level])
  have q : (2.003 : ℝ) * (1 / 2.7 ^ 50) ≤ 1 / 2 ^ 64 := by norm_num
  linarith

include hv in
/-- **Control.** The shifted normal is no pattern. As a target it lets every response pass with no error. -/
theorem shifted_escapes (B : ℝ) : ∃ t : Test d, t.error B 1 (fun z => ENNReal.ofReal (tilt B ⟪t.v, z⟫)) = 0 :=
  ⟨⟨v, hv, fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩, by
    simp [Test.error, hell, ENNReal.toReal_ofReal (show 0 ≤ tilt B _ from (exp_pos _).le)]⟩

end LowerBounds.Reject.Hidden.Witness
