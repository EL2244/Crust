import Glaze.Game.Statement.Continuous
import JointTest.Proof.NonceMix
import Common.Tools.GaussBand
import Common.Tools.GaussMass
import Common.Tools.GaussVec
import Common.Tools.Product
import Common.Tools.Ratio
import Common.Laws
/-! # Rounding to the grid: normal errors become Gaussian grid values -/
noncomputable section
namespace Glaze.Game.NormalForm
open Common hiding Vec
open Common.Gauss Common.Subgaussian JointTest JointTest.Proof MeasureTheory ProbabilityTheory Real Function
open scoped ENNReal

/-! ## One coefficient -/
/-- The rounding of one real. -/
def near (y : ℝ) : PMF ℤ := gauss 2 (64 * y)
theorem measurable_near (j : ℤ) : Measurable (near · j) := by
  simp only [near, ← ofReal_dpm two_ne_zero]
  exact ENNReal.measurable_ofReal.comp ((measurable_dpm 2 j).comp (measurable_const_mul 64))
theorem near_add (y : ℝ) (t : ℤ) (φ : ℤ → ℝ≥0∞) : mean (near (y + t / 64)) φ = mean (near y) fun j => φ (j + t) := by
  rw [near, near, ← mean_map _ (· + t), gauss_map_add two_ne_zero, mul_add, mul_div_cancel₀ _ (by norm_num)]

theorem delta_small : delta 2 ≤ 2⁻¹ ^ 112 := delta_two_le.trans (by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg two_pos.le]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
/-- The masses of a rounded normal draw, between two multiples of the normal density at the points of the grid. -/
theorem rounded_mem {σ : ℝ} (h : 2⁻¹ ≤ σ) (j : ℤ) :
    .ofReal (phi1 (64 * σ) j) ≤ .ofReal (1 + delta 2) * mix (gaussianReal 0 (√(σ ^ 2 - 2⁻¹ ^ 10) ^ 2).toNNReal) near j ∧
    mix (gaussianReal 0 (√(σ ^ 2 - 2⁻¹ ^ 10) ^ 2).toNNReal) near j ≤ .ofReal (1 - delta 2)⁻¹ * .ofReal (phi1 (64 * σ) j) := by
  have v : 0 < σ ^ 2 - 2⁻¹ ^ 10 := by nlinarith
  have sq := sq_sqrt v.le
  have ha := sqrt_pos.2 v
  generalize √(σ ^ 2 - 2⁻¹ ^ 10) = a at sq ha
  have h0 : 0 < σ := by linarith
  have hs : 0 < 64 * σ := by positivity
  have hw : 0 < a / (32 * σ) := by positivity
  have d := one_add_delta_pos 2
  have d' : 0 ≤ (1 - delta 2)⁻¹ := inv_nonneg.2 (sub_nonneg.2 (delta_small.trans (by norm_num)))
  have join (e : ℝ) : phi1 a (e - 0) * phi1 2 (j - 64 * e) = phi1 (64 * σ) j * phi1 (a / (32 * σ)) (e - a ^ 2 * j / (64 * σ ^ 2)) := by
    simp only [phi1, rho, div_mul_div_comm, ← exp_add]
    congr 1
    · congr 1
      have : σ ^ 2 = a ^ 2 + 1 / 1024 := by rw [sq]; norm_num
      simp only [mul_pow, div_pow, this]
      field_simp; ring
    · field_simp; norm_num
  have m (s c : ℝ) : Measurable fun e : ℝ => ENNReal.ofReal (phi1 s (e - c)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi1 s).measurable.comp (measurable_sub_const c))
  have one : ∫⁻ e, ENNReal.ofReal (phi1 (a / (32 * σ)) (e - a ^ 2 * j / (64 * σ ^ 2))) = 1 := by
    simp only [← gaussianPDFReal_eq_phi1 hw]; exact lintegral_gaussianPDF_eq_one _ (sq0_ne hw)
  have law : gaussianReal 0 (a ^ 2).toNNReal = volume.withDensity fun e => .ofReal (phi1 a (e - 0)) := by
    simp only [← gaussianPDFReal_eq_phi1 ha]
    rw [toNNReal_of_nonneg (sq_nonneg a)]; exact gaussianReal_of_var_ne_zero _ (sq0_ne ha)
  have sum : ENNReal.ofReal (phi1 (64 * σ) j) = ∫⁻ e, .ofReal (phi1 a (e - 0) * phi1 2 (j - 64 * e)) := by
    simp only [join, ENNReal.ofReal_mul (phi1_pos hs _).le]
    rw [lintegral_const_mul _ (m ..), one, mul_one]
  rw [mix_apply _ measurable_near, law, lintegral_withDensity_eq_lintegral_mul _ (m ..) (measurable_near j), sum,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [Pi.mul_apply, near, ← ofReal_dpm two_ne_zero]
  refine ⟨lintegral_mono fun e => ?_, lintegral_mono fun e => ?_⟩
  · rw [← ENNReal.ofReal_mul (phi1_pos ha _).le, ← ENNReal.ofReal_mul d.le, mul_left_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((inv_mul_le_iff₀ d).1 (dpm_mem one_le_two le_rfl (64 * e) j).1) (phi1_pos ha _).le)
  · rw [← ENNReal.ofReal_mul (phi1_pos ha _).le, ← ENNReal.ofReal_mul d', mul_left_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dpm_mem one_le_two le_rfl (64 * e) j).2 (phi1_pos ha _).le)
/-- The masses on the grid are covered by those of a rounded normal draw. -/
theorem covers_one {σ : ℝ} (h : 2⁻¹ ≤ σ) : RatioLe (.ofReal (1 + 2⁻¹ ^ 110)) (gauss (64 * σ))
    (mix (gaussianReal 0 (√(σ ^ 2 - 2⁻¹ ^ 10) ^ 2).toNNReal) near) := fun j => by
  have hs : 0 < 64 * σ := by linarith
  refine le_trans ?_ ((rounded_mem h j).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  · rw [gauss_apply hs.ne', sub_zero]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (rho_pos ..).le (by positivity) (le_theta_zero hs))
  · linarith [delta_small, show (2⁻¹ ^ 112 : ℝ) ≤ 2⁻¹ ^ 110 by norm_num]
/-- And the other way round. -/
theorem covered_one {σ : ℝ} (h : 2⁻¹ ≤ σ) : RatioLe (.ofReal (1 + 2⁻¹ ^ 110))
    (mix (gaussianReal 0 (√(σ ^ 2 - 2⁻¹ ^ 10) ^ 2).toNNReal) near) (gauss (64 * σ)) := fun j => by
  have hs : 0 < 64 * σ := by linarith
  have d := one_add_delta_pos 2
  have d₀ : 0 < 1 - delta 2 := sub_pos.2 (delta_small.trans_lt (by norm_num))
  have up := (inv_mul_le_iff₀ d).1 (dpm_mem one_le_two (show 2 ≤ 64 * σ by linarith) 0 j).1
  rw [sub_zero] at up
  refine (rounded_mem h j).2.trans ?_
  rw [← ofReal_dpm hs.ne', ← ENNReal.ofReal_mul (inv_nonneg.2 d₀.le), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left up (inv_nonneg.2 d₀.le)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ d₀).2 ?_) (dpm_nonneg ..)
  nlinarith [delta_small, delta_nonneg 2, show (2⁻¹ ^ 112 : ℝ) * 4 = 2⁻¹ ^ 110 by norm_num, show (2⁻¹ ^ 110 : ℝ) ≤ 1 by norm_num]

/-! ## All coefficients -/
theorem rounding_eq (y : RealPair) : rounding y = indep₂ (fun i => near (y.1 i)) fun i => near (y.2 i) := (rfl)
theorem measurable_all {n : ℕ} (j : Fin n → ℤ) : Measurable fun y : Fin n → ℝ => ∏ i, near (y i) (j i) :=
  Finset.measurable_prod _ fun i _ => (measurable_near _).comp (measurable_pi_apply i)
theorem measurable_rounding (b : Pair) : Measurable (rounding · b) := by
  simp only [rounding_eq, indep₂_apply]
  exact ((measurable_all b.1).fun_comp measurable_fst).fun_mul ((measurable_all b.2).fun_comp measurable_snd)
theorem measurable_noisy {n : ℕ} (b : Common.Vec n Fq) : Measurable (noisy b) := Measurable.of_eval fun i =>
  (measurable_fract.comp (((measurable_pi_apply i).const_add _).div_const _)).const_mul _
theorem lintegral_near {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : Fin n → ℤ) :
    ∫⁻ y, ∏ i, near (y i) (j i) ∂Measure.pi (fun _ => μ) = ∏ i, mix μ near (j i) := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi fun i => (measurable_near (j i)).aemeasurable)
    fun i => (measurable_near _).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ => ((measurePreserving_eval (fun _ => μ) i).lintegral_comp (measurable_near _)).trans
    (mix_apply μ measurable_near _).symm
theorem mix_rounding (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mix ((Measure.pi fun _ => μ).prod (.pi fun _ => ν)) rounding = indep₂ (fun _ => mix μ near) fun _ => mix ν near := by
  ext b
  rw [mix_apply _ measurable_rounding, indep₂_apply, ← lintegral_near, ← lintegral_near,
    ← lintegral_prod_mul (measurable_all _).aemeasurable (measurable_all _).aemeasurable]
  simp only [rounding_eq, indep₂_apply]

/-- The rounded errors, with no secret added. -/
def errors (σ : ℝ × ℝ) : PMF Pair := mix ((Common.normal 5 (narrower σ).1).prod (Common.normal 6 (narrower σ).2)) rounding
theorem ratio_all : ENNReal.ofReal (1 + 2⁻¹ ^ 110) ^ (5 * 256) * ENNReal.ofReal (1 + 2⁻¹ ^ 110) ^ (6 * 256) ≤ .ofReal (1 + 2⁻¹ ^ 97) := by
  rw [← pow_add, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp _)) _).trans ?_)
  rw [← exp_nat_mul]
  exact (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
theorem covers_errors {σ : ℝ × ℝ} (h₁ : 2⁻¹ ≤ σ.1) (h₂ : 2⁻¹ ≤ σ.2) :
    RatioLe (.ofReal (1 + 2⁻¹ ^ 97)) (gauss₂ (64 * σ.1) (64 * σ.2)) (errors σ) ∧
    RatioLe (.ofReal (1 + 2⁻¹ ^ 97)) (errors σ) (gauss₂ (64 * σ.1) (64 * σ.2)) := by
  rw [errors, Common.normal, Common.normal, mix_rounding]
  exact ⟨(ratioLe_indep₂ (fun _ => covers_one h₁) fun _ => covers_one h₂).mono ratio_all,
    (ratioLe_indep₂ (fun _ => covered_one h₁) fun _ => covered_one h₂).mono ratio_all⟩

/-- What the reduction reads of the rounded samples. -/
def view (b : Pair) : Pair × Common.Vec 5 Fq × Common.Vec 6 Fq :=
  ((fun i => b.1 i % 64, fun i => b.2 i % 64), modq fun i => b.1 i / 64, modq fun i => b.2 i / 64)
theorem each_noisy {n : ℕ} (c : Common.Vec n Fq) (e : Common.Vec n ℝ) (φ : Common.Vec n ℤ → Common.Vec n Fq → ℝ≥0∞) :
    mean (each _ fun i => near (noisy c e i)) (fun b => φ (fun i => b i % 64) (modq fun i => b i / 64)) =
      mean (each _ fun i => near (e i)) fun b => φ (fun i => b i % 64) (modq (fun i => b i / 64) + c) := by
  let t (i) : ℤ := (c i).val - q * ⌊((c i).val + e i) / q⌋
  have s (i) : near (noisy c e i) = gauss 2 (64 * e i + (64 * t i : ℤ)) := by
    rw [near, noisy, Int.fract, mul_sub (q : ℝ), mul_div_cancel₀ _ (by norm_num [q])]
    congr 1; simp only [t]; push_cast; ring
  simp only [s]
  rw [← each_gauss_map_add (fun _ => two_ne_zero), mean_map]
  refine congrArg _ (funext fun b => congrArg₂ φ (funext fun i => Int.add_mul_emod_self_left ..) (funext fun i => ?_))
  simp only [modq, Pi.add_apply, Int.add_mul_ediv_left _ _ (show (64 : ℤ) ≠ 0 by norm_num), t, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val]
theorem rounding_noisy (c : Common.Vec 5 Fq × Common.Vec 6 Fq) (e : RealPair) (φ : Pair × Common.Vec 5 Fq × Common.Vec 6 Fq → ℝ≥0∞) :
    mean (rounding (noisy c.1 e.1, noisy c.2 e.2)) (fun b => φ (view b)) =
      mean (rounding e) fun b => φ ((view b).1, (view b).2.1 + c.1, (view b).2.2 + c.2) := by
  rw [rounding_eq, rounding_eq, mean_indep₂, mean_indep₂]
  simp only [view]
  refine (mean_congr _ fun a _ => each_noisy c.2 e.2 fun r u => φ ((fun i => a i % 64, r), modq fun i => a i / 64, u)).trans ?_
  exact each_noisy c.1 e.1 fun r u => mean (each _ fun i => near (e.2 i)) fun b =>
    φ ((r, fun i => b i % 64), u, modq (fun i => b i / 64) + c.2)
/-- The view is that of the errors, moved by the vectors under them. -/
theorem mean_blurred (σ : ℝ × ℝ) (c : Common.Vec 5 Fq × Common.Vec 6 Fq) (φ : Pair × Common.Vec 5 Fq × Common.Vec 6 Fq → ℝ≥0∞) :
    mean (blurred (narrower σ) rounding c) (fun b => φ (view b)) =
      mean (errors σ) fun b => φ ((view b).1, (view b).2.1 + c.1, (view b).2.2 + c.2) := by
  have p (n a) : IsProbabilityMeasure (Common.normal n a) := by unfold Common.normal; infer_instance
  have m (b) : Measurable fun e : RealPair => rounding (noisy c.1 e.1, noisy c.2 e.2) b := by
    simp only [rounding_eq, indep₂_apply]
    exact ((measurable_all b.1).fun_comp ((measurable_noisy _).fun_comp measurable_fst)).fun_mul
      ((measurable_all b.2).fun_comp ((measurable_noisy _).fun_comp measurable_snd))
  rw [errors, blurred, mean_mix _ measurable_rounding, mean_mix _ m]
  exact lintegral_congr fun e => rounding_noisy c e φ

end Glaze.Game.NormalForm
