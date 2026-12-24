import Ml87.Glaze.Centred.Game.Proof.Figures.Sphere
import Glaze.Proof.Forced
-- A copy of `Glaze.Centred.Game.Proof.Figures.RoundingWave` at the constants of ML-DSA-87.
/-! # The characteristic function of a uniform direction -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace Nat Topology

/-- `∫₋₁¹ (1 - t²)ⁿ e^{i l t} dt`. -/
def wave (n : ℕ) (l : ℝ) : ℂ := ∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ n * Complex.exp (Complex.I * l * t)

/-- Two integrations by parts. -/
theorem wave_step (n : ℕ) (l : ℝ) :
    (l : ℂ) ^ 2 * wave (n + 2) l = 2 * (n + 2) * (2 * n + 3) * wave (n + 1) l - 4 * (n + 1) * (n + 2) * wave n l := by
  have d (z : ℂ) : HasDerivAt (fun z : ℂ => (-(2 * (n + 2)) * (z * (1 - z ^ 2) ^ (n + 1)) - Complex.I * l * (1 - z ^ 2) ^ (n + 2)) *
      Complex.exp (Complex.I * l * z))
      ((l : ℂ) ^ 2 * ((1 - z ^ 2) ^ (n + 2) * Complex.exp (Complex.I * l * z)) -
        2 * (n + 2) * (2 * n + 3) * ((1 - z ^ 2) ^ (n + 1) * Complex.exp (Complex.I * l * z)) +
        4 * (n + 1) * (n + 2) * ((1 - z ^ 2) ^ n * Complex.exp (Complex.I * l * z))) z := by
    have p := (hasDerivAt_pow 2 z).const_sub 1
    refine (((((hasDerivAt_id' z).mul (p.pow (n + 1))).const_mul _).sub ((p.pow (n + 2)).const_mul _)).mul
      ((hasDerivAt_id' z).const_mul (Complex.I * l)).cexp).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, show n + 2 - 1 = n + 1 from rfl]
    push_cast
    linear_combination (-(l : ℂ) ^ 2 * (1 - z ^ 2) ^ (n + 2) * Complex.exp (Complex.I * l * z)) * Complex.I_sq
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1) (fun t _ => (d t).comp_ofReal)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  simp only [Complex.ofReal_neg, Complex.ofReal_one, even_two, Even.neg_pow, one_pow, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, zero_pow, mul_zero, zero_mul, OfNat.ofNat_ne_zero] at this
  unfold wave
  linear_combination this

theorem norm_wave_le (n : ℕ) (l : ℝ) : ‖wave n l‖ ≤ 2 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht => ?_).trans (by norm_num)
  rw [Set.uIoc_of_le (by norm_num)] at ht
  have e : Complex.I * l * t = ((l * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

theorem wave_decay {l : ℝ} (hl : 1000 ≤ l) : ∀ n ≤ 126,
    ‖wave n l‖ * l ^ n ≤ 2 * l * 3 ^ n * n ! ∧ ‖wave (n + 1) l‖ * l ^ n ≤ 2 * 3 ^ (n + 1) * (n + 1)!
  | 0, _ => by
    have := norm_wave_le 0 l
    have := norm_wave_le 1 l
    constructor <;> simp <;> linarith
  | n + 1, hn => by
    obtain ⟨a, b⟩ := wave_decay hl n (by omega)
    have l0 : 0 < l := by linarith
    have n' : (n : ℝ) ≤ 126 := by exact_mod_cast (by omega : n ≤ 126)
    refine ⟨by rw [pow_succ l]; nlinarith, le_of_mul_le_mul_left ?_ l0⟩
    have s : l ^ 2 * ‖wave (n + 2) l‖ ≤ 2 * (n + 2) * (2 * n + 3) * ‖wave (n + 1) l‖ + 4 * (n + 1) * (n + 2) * ‖wave n l‖ := by
      have := (congrArg norm (wave_step n l)).trans_le (norm_sub_le _ _)
      rw [show (2 * (n + 2) * (2 * n + 3) : ℂ) = ((2 * (n + 2) * (2 * n + 3) : ℝ) : ℂ) by push_cast; ring,
        show (4 * (n + 1) * (n + 2) : ℂ) = ((4 * (n + 1) * (n + 2) : ℝ) : ℂ) by push_cast; ring] at this
      simp only [norm_mul, norm_pow, Complex.norm_real] at this
      rwa [Real.norm_of_nonneg l0.le, ← norm_mul, ← norm_mul, ← norm_mul, ← norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at this
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ 3, pow_succ 3] at *
    push_cast at *
    have f : (0 : ℝ) < 3 ^ n * n ! := by positivity
    calc l * (‖wave (n + 1 + 1) l‖ * l ^ (n + 1)) = l ^ 2 * ‖wave (n + 2) l‖ * l ^ n := by ring
      _ ≤ 2 * (n + 2) * (2 * n + 3) * (‖wave (n + 1) l‖ * l ^ n) + 4 * (n + 1) * (n + 2) * (‖wave n l‖ * l ^ n) := by
        have := mul_le_mul_of_nonneg_right s (pow_pos l0 n).le
        linarith
      _ ≤ 2 * (n + 2) * (2 * n + 3) * (2 * (3 ^ n * 3) * ((n + 1) * n !)) + 4 * (n + 1) * (n + 2) * (2 * l * 3 ^ n * n !) := by
        gcongr
      _ = 2 * (n + 1) * (n + 2) * (3 ^ n * n !) * (6 * (2 * n + 3) + 4 * l) := by ring
      _ ≤ 2 * (n + 1) * (n + 2) * (3 ^ n * n !) * (9 * l) := by gcongr; linarith
      _ = _ := by ring

/-- The characteristic function of a uniform direction in `ℝ²⁵⁷`. -/
theorem sphere_wave (v : Vec 257) : ∫ u, Complex.exp (Complex.I * (-⟪v, u⟫ : ℝ)) ∂sphereLaw 257 = dens * wave 127 ‖v‖ := by
  have e : projLaw 256 ‖v‖ = (projLaw 256 1).map (‖v‖ * ·) := by
    rw [projLaw, projLaw, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext u; simp
  rw [← integral_map (f := fun x : ℝ => Complex.exp (Complex.I * x))
      (show AEMeasurable (fun u : Vec 257 => -⟪v, u⟫) (sphereLaw 257) by fun_prop) (by fun_prop),
    sphereLaw_map_inner 256 v _ rfl (norm_nonneg _), e, integral_map (by fun_prop) (by fun_prop), projLaw_eq,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top), wave,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg dens_pos.le (pow_nonneg (by nlinarith [ht.1, ht.2]) _)), Complex.real_smul]
  push_cast
  rw [mul_assoc, mul_assoc]

theorem norm_sphere_wave (v : Vec 257) (hv : 1000 ≤ ‖v‖) :
    ‖∫ u, Complex.exp (Complex.I * (-⟪v, u⟫ : ℝ)) ∂sphereLaw 257‖ ≤ dens * (2 * 3 ^ 127 * (127 ! : ℕ)) / ‖v‖ ^ 126 := by
  rw [sphere_wave, norm_mul, Complex.norm_real, Real.norm_of_nonneg dens_pos.le, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 (wave_decay hv 126 le_rfl).2) dens_pos.le

end Glaze.Game.Qty
