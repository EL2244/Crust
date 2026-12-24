import AllLive.Proof.Facts.Rule
import Common.Tools.GaussConv
/-! # A pad from three discrete Gaussians is close to a rounded normal variable -/
namespace AllLive.Proof
open Common Common.Gauss Real MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The mean of `exp(-x t)` over `[-1/2, 1/2]` is at least 1, so the normal mass of a cell is not far below the density. -/
theorem cell_mass {s : ℝ} (hs : 1 ≤ s) (x : ℝ) :
    (1 - 1 / (24 * s ^ 2)) * rho s x ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), rho s (x + t) := by
  have s0 : 0 < s := by linarith
  have c : Continuous fun t => rho s (x + t) := by unfold rho; fun_prop
  have low (t : ℝ) : rho s x * (1 - x * t / s ^ 2 - t ^ 2 / (2 * s ^ 2)) ≤ rho s (x + t) := by
    have : rho s (x + t) = rho s x * exp (-(x * t / s ^ 2) - t ^ 2 / (2 * s ^ 2)) := by
      rw [rho, rho, ← exp_add]; congr 1; field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(x * t / s ^ 2) - t ^ 2 / (2 * s ^ 2))]) (rho_pos _ _).le
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (c.intervalIntegrable _ _) fun t _ => low t)
  have e : (fun t : ℝ => rho s x * (1 - x * t / s ^ 2 - t ^ 2 / (2 * s ^ 2))) =
      fun t => rho s x - rho s x * x / s ^ 2 * t - rho s x / (2 * s ^ 2) * t ^ 2 := by funext t; ring
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; field_simp; ring

/-- The mass of a rounded normal variable of deviation `s`. -/
theorem rounded_mass {s : ℝ} (hs : 1 ≤ s) (x : ℤ) :
    ENNReal.ofReal ((1 - 1 / (24 * s ^ 2)) * rho s x / (s * √(2 * π))) ≤ MomentMatching.γ1 {ξ | round (s * ξ) = x} := by
  have s0 : 0 < s := by linarith
  have set : {ξ : ℝ | round (s * ξ) = x} = Set.Ico ((x - 1 / 2) / s) ((x + 1 / 2) / s) := by
    ext ξ
    rw [Set.mem_setOf_eq, round_eq, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ s0, lt_div_iff₀ s0]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have le' : ((x : ℝ) - 1 / 2) / s ≤ (x + 1 / 2) / s := by gcongr; linarith
  rw [set, gaussianReal_apply_eq_integral 0 one_ne_zero, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le le']
  refine ENNReal.ofReal_le_ofReal ?_
  have sub := intervalIntegral.integral_comp_add_div (a := -1 / 2) (b := 1 / 2) (gaussianPDFReal 0 1) s0.ne' (x / s)
  have e (t : ℝ) : gaussianPDFReal 0 1 (x / s + t / s) = (√(2 * π))⁻¹ * rho s (x + t) := by
    simp only [gaussianPDFReal, rho, NNReal.coe_one, mul_one, sub_zero]
    congr 2; field_simp
  simp only [e, intervalIntegral.integral_const_mul, smul_eq_mul] at sub
  rw [show ((x : ℝ) - 1 / 2) / s = x / s + -1 / 2 / s by ring, show ((x : ℝ) + 1 / 2) / s = x / s + 1 / 2 / s by ring,
    div_le_iff₀ (by positivity), mul_comm _ (s * _), mul_comm s, mul_assoc, ← sub, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact cell_mass hs x

theorem ratio_conv {k : ℝ≥0∞} {p q q' : PMF ℤ} (h : RatioLe k q q') (n : ℤ) (hn : n ≠ 0) :
    RatioLe k (conv p (q.map (n * ·))) (conv p (q'.map (n * ·))) := fun z => by
  have m (y : ℤ) : q.map (n * ·) y ≤ k * q'.map (n * ·) y := by
    rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun a => by split_ifs <;> simp [h a]
  rw [conv_apply, conv_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun y => by rw [mul_left_comm]; gcongr; exact m y

theorem padNear : PadNear := by
  intro x
  have a0 : (0 : ℝ) < √(2 ^ 31) := by positivity
  have a2 : √(2 ^ 31 : ℝ) ^ 2 = 2 ^ 31 := Real.sq_sqrt (by norm_num)
  have b0 : (0 : ℝ) < √(2 ^ 31 + 2 ^ 59) := by positivity
  have b2 : √(2 ^ 31 + 2 ^ 59 : ℝ) ^ 2 = 2 ^ 31 + 2 ^ 59 := Real.sq_sqrt (by norm_num)
  have shape : (each 3 fun _ => gauss √(2 ^ 31)).map (fun g => g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2) =
      conv (gauss √(2 ^ 31)) ((conv (gauss √(2 ^ 31)) ((gauss √(2 ^ 31)).map ((2 ^ 14 : ℤ) * ·))).map ((2 ^ 14 : ℤ) * ·)) :=
    ext_mean fun φ => by
      simp only [conv, each, mean_map, mean_bind', mean_pure']
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg φ ?_)))
      change a + 2 ^ 14 * b + 2 ^ 28 * c = _; ring
  have one := (conv_gauss_scaled (α := 2) a0 a0 b0 (2 ^ 14) (by rw [a2, b2]; norm_num) (by norm_num)
    (by rw [← sq, a2]; exact abs_le_of_sq_le_sq' (by rw [mul_pow, b2]; norm_num) (by norm_num) |>.2) 0 0).1
  have two := (conv_gauss_scaled (α := 2) a0 b0 ς_pos (2 ^ 14) (by rw [a2, b2, ς_sq]; norm_num) (by norm_num)
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, a2, b2, ς_sq]; norm_num) (by positivity) |>.2) 0 0).1
  simp only [mul_zero, add_zero] at one two
  have s1 : 1 ≤ ς := abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) ς_pos.le |>.2
  have d : delta 2 ≤ 1 / 2 ^ 112 := delta_two_le.trans (by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have k : (1 + delta 2) / (1 - delta 2) ≤ 1 + 1 / 2 ^ 110 := by
    rw [div_le_iff₀ (by linarith [delta_lt_one (a := 2) (by norm_num)])]; nlinarith
  have g : gauss ς 0 x ≤ .ofReal (rho ς x / (ς * √(2 * π))) := by
    rw [gauss_apply ς_pos.ne', sub_zero]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (rho_pos _ _).le (by have := ς_pos; positivity) (le_theta_zero ς_pos))
  rw [shape]
  refine (ratio_conv one _ (by norm_num) x).trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal k)
    ((two x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal k) g))).trans ?_)
  refine le_trans ?_ (mul_le_mul' le_rfl (rounded_mass s1 x))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ς_sq,
    ← mul_assoc, mul_div_assoc, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num)
    (div_nonneg (rho_pos _ _).le (by have := ς_pos; positivity)))
end AllLive.Proof
