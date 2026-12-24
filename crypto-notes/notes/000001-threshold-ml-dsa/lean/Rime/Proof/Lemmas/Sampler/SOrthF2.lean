import Common.Smoothing.Proof.Variance
import Rime.Proof.Lemmas.Sampler.SOrthF1
import Rime.Proof.Lemmas.Sampler.SOrthStmt

open scoped BigOperators Nat FourierTransform
open MeasureTheory Filter Asymptotics

namespace Rime.Lemmas.Sampler.S.Orth.F
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

noncomputable def fC (w : ℝ) (n : ℕ) : ℝ → ℂ := fun x => ((gN w x * psi w x n : ℝ) : ℂ)

theorem hasDerivAt_fC (w x : ℝ) (n : ℕ) : HasDerivAt (fC w n) (-(fC w (n + 1) x)) x := by
  have h := (hasDerivAt_gNpsi w x n).ofReal_comp
  refine h.congr_deriv ?_
  simp [fC]

theorem differentiable_fC (w : ℝ) (n : ℕ) : Differentiable ℝ (fC w n) :=
  fun x => (hasDerivAt_fC w x n).differentiableAt

theorem continuous_fC (w : ℝ) (n : ℕ) : Continuous (fC w n) := (differentiable_fC w n).continuous

theorem iteratedDeriv_fC (w : ℝ) (k : ℕ) :
    iteratedDeriv k (fC w 0) = fun x => (-1 : ℂ) ^ k * fC w k x := by
  induction k with
  | zero => funext x; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact ((hasDerivAt_fC w x k).const_mul ((-1 : ℂ) ^ k)).deriv.trans (by ring)

theorem contDiff_fC0 (w : ℝ) (N : ℕ∞) : ContDiff ℝ N (fC w 0) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => by
    rw [iteratedDeriv_fC]
    exact fun x => ((differentiable_fC w m) x).const_mul _

theorem integrable_fC {w : ℝ} (hw : 0 < w) (n : ℕ) : Integrable (fC w n) := by
  obtain ⟨K, -, hb⟩ := gNpsi_le hw n
  have hint : Integrable (fun x : ℝ => K * Real.exp (-(1 / (4 * w)) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul K
  refine hint.mono' (continuous_fC w n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have e : -(1 / (4 * w)) * x ^ 2 = -x ^ 2 / (4 * w) := by ring
  simp only [fC, Complex.norm_real, Real.norm_eq_abs, e]
  exact hb x

theorem fourier_const_mul (c : ℂ) (f : ℝ → ℂ) : 𝓕 (fun x => c * f x) = fun t => c * 𝓕 f t := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext v; ring

theorem fourier_gN {w : ℝ} (hw : 0 < w) :
    𝓕 (fC w 0) = fun t => ((Real.exp (-(2 * Real.pi ^ 2 * w * t ^ 2)) : ℝ) : ℂ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set β : ℝ := 1 / (2 * Real.pi * w) with hβ
  have hβpos : 0 < β := by positivity
  have hb : 0 < ((β : ℂ)).re := by simpa using hβpos
  have hs : 0 < √(2 * Real.pi * w) := Real.sqrt_pos.2 (by positivity)
  have hform : fC w 0 = fun x : ℝ => ((1 / √(2 * Real.pi * w) : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (β : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    simp only [fC, gN, psi_zero, mul_one]
    have : -(Real.pi : ℂ) * (β : ℂ) * (x : ℂ) ^ 2 = ((-x ^ 2 / (2 * w) : ℝ) : ℂ) := by
      rw [hβ]; push_cast; field_simp
    rw [this, ← Complex.ofReal_exp]; push_cast; ring
  rw [hform, fourier_const_mul, fourier_gaussian_pi hb]
  funext t
  have hsq : (β : ℂ) ^ (1 / 2 : ℂ) = ((√β : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hβpos.le]; push_cast; ring_nf
  have hsβ : √β = 1 / √(2 * Real.pi * w) := by
    rw [hβ, Real.sqrt_div' 1 (by positivity), Real.sqrt_one]
  rw [hsq, hsβ]
  dsimp only
  have hex : -(Real.pi : ℂ) / (β : ℂ) * (t : ℂ) ^ 2 = ((-(2 * Real.pi ^ 2 * w * t ^ 2)) : ℝ) := by
    rw [hβ]; push_cast; field_simp
  rw [hex, ← Complex.ofReal_exp]
  have hsC : ((√(2 * Real.pi * w) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp

theorem fourier_fC {w : ℝ} (hw : 0 < w) (n : ℕ) :
    𝓕 (fC w n) = fun t : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ n *
      ((Real.exp (-(2 * Real.pi ^ 2 * w * t ^ 2)) : ℝ) : ℂ) := by
  have hI := Real.fourier_iteratedDeriv (contDiff_fC0 w n)
    (fun m _ => by rw [iteratedDeriv_fC]; exact (integrable_fC hw m).const_mul _) (le_refl (n : ℕ∞))
  have hf : fC w n = fun x => (-1 : ℂ) ^ n * iteratedDeriv n (fC w 0) x := by
    rw [iteratedDeriv_fC]; funext x; rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hf, fourier_const_mul, hI, fourier_gN hw]
  funext t
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  ring

theorem pow_abs_le_exp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ^ n ≤ K * Real.exp (a * t ^ 2) := by
  refine ⟨(1 / a) ^ n * (n ! : ℝ) * Real.exp a, by positivity, fun t => ?_⟩
  have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1)]
  have hu : 0 ≤ a * (1 + t ^ 2) := by positivity
  have h2 := Real.pow_div_factorial_le_exp _ hu n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h2
  have h3 : (1 + t ^ 2) ^ n = (1 / a) ^ n * (a * (1 + t ^ 2)) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  have h4 : Real.exp (a * (1 + t ^ 2)) = Real.exp a * Real.exp (a * t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc |t| ^ n ≤ (1 + t ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg t) h1 n
    _ = (1 / a) ^ n * (a * (1 + t ^ 2)) ^ n := h3
    _ ≤ (1 / a) ^ n * (Real.exp (a * (1 + t ^ 2)) * n !) := by gcongr
    _ = (1 / a) ^ n * (n ! : ℝ) * Real.exp a * Real.exp (a * t ^ 2) := by rw [h4]; ring

theorem isBigO_of_gauss {f : ℝ → ℂ} {a K : ℝ} (ha : 0 < a)
    (hb : ∀ x, ‖f x‖ ≤ K * Real.exp (-a * x ^ 2)) :
    f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  have hL := isLittleO_exp_neg_mul_sq_cocompact (a := (a : ℂ)) (by simpa using ha) (-(2 : ℝ))
  refine (IsBigO.of_bound K (Eventually.of_forall fun x => ?_)).trans hL.isBigO
  rw [Complex.norm_exp]
  have : (-(a : ℂ) * (x : ℂ) ^ 2).re = -a * x ^ 2 := by
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring]
    rw [show -(a : ℂ) * ((x ^ 2 : ℝ) : ℂ) = ((-a * x ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [this]
  exact hb x

theorem decay_fC {w : ℝ} (hw : 0 < w) (n : ℕ) :
    fC w n =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  obtain ⟨K, -, hb⟩ := gNpsi_le hw n
  refine isBigO_of_gauss (a := 1 / (4 * w)) (K := K) (by positivity) fun x => ?_
  have e : -(1 / (4 * w)) * x ^ 2 = -x ^ 2 / (4 * w) := by ring
  simp only [fC, Complex.norm_real, Real.norm_eq_abs, e]
  exact hb x

theorem decay_fourier_fC {w : ℝ} (hw : 0 < w) (n : ℕ) :
    𝓕 (fC w n) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨K, hK, hb⟩ := pow_abs_le_exp (a := Real.pi ^ 2 * w) (by positivity) n
  rw [fourier_fC hw n]
  refine isBigO_of_gauss (a := Real.pi ^ 2 * w) (K := (2 * Real.pi) ^ n * K) (by positivity) fun t => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hn : ‖(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]
    norm_num
  rw [hn, mul_pow]
  have he : Real.exp (-(2 * Real.pi ^ 2 * w * t ^ 2)) =
      Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hb' : |t| ^ n * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) ≤ K := by
    have h1 := hb t
    have h2 : Real.exp (Real.pi ^ 2 * w * t ^ 2) * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc |t| ^ n * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2)
        ≤ K * Real.exp (Real.pi ^ 2 * w * t ^ 2) * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) := by gcongr
      _ = K := by rw [mul_assoc, h2, mul_one]
  rw [he]
  calc (2 * Real.pi) ^ n * |t| ^ n * (Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) *
        Real.exp (-(Real.pi ^ 2 * w) * t ^ 2))
      = (2 * Real.pi) ^ n * (|t| ^ n * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2)) *
          Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) := by ring
    _ ≤ (2 * Real.pi) ^ n * K * Real.exp (-(Real.pi ^ 2 * w) * t ^ 2) := by gcongr

theorem summable_norm_fourier_fC {w : ℝ} (hw : 0 < w) (n : ℕ) :
    Summable fun ω : ℤ => ‖𝓕 (fC w n) ω‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((decay_fourier_fC hw n).norm_left.comp_tendsto Int.tendsto_coe_cofinite)

theorem poissonK : PoissonK := by
  intro w θ n hw
  obtain ⟨K, hK, hb⟩ := gNpsi_le hw n
  have hsum : Summable (fun g : ℤ => gN w (θ + g) * psi w (θ + g) n) := by
    refine Summable.of_norm_bounded ((Common.Smoothing.summable_theta (u := 2 * w) (by positivity) (-θ)).mul_left K)
      (fun g => ?_)
    rw [Real.norm_eq_abs]
    have e : -((g : ℝ) - -θ) ^ 2 / (2 * (2 * w)) = -(θ + g) ^ 2 / (4 * w) := by ring
    rw [e]; exact hb _
  refine ⟨hsum, ?_⟩
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (continuous_fC w n) one_lt_two
    (decay_fC hw n) ((summable_norm_fourier_fC hw n).of_norm) θ
  have hterm : ∀ ω : ℤ, 𝓕 (fC w n) ω * fourier ω (θ : UnitAddCircle) =
      (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ n *
        ((Real.exp (-(2 * Real.pi ^ 2 * w * (ω : ℝ) ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (θ : ℂ)) := by
    intro ω
    rw [fourier_fC hw n, fourier_coe_apply]
    push_cast
    ring_nf
  have hsumC : Summable fun ω : ℤ => 𝓕 (fC w n) ω * fourier ω (θ : UnitAddCircle) := by
    refine Summable.of_norm_bounded (summable_norm_fourier_fC hw n) (fun ω => ?_)
    rw [norm_mul]
    have : ‖fourier ω (θ : UnitAddCircle)‖ = 1 := by
      rw [fourier_coe_apply, Complex.norm_exp]
      simp
    rw [this, mul_one]
  have hL : ((Bk w θ n : ℝ) : ℂ) = ∑' g : ℤ, fC w n (θ + g) := by
    unfold Bk; rw [Complex.ofReal_tsum]; rfl
  rw [hL, hP]
  have := hsumC.hasSum
  simp_rw [hterm] at this ⊢
  convert this using 2

end Rime.Lemmas.Sampler.S.Orth.F
