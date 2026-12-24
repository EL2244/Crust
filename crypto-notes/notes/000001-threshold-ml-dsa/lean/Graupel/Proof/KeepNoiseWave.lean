import Common.Tools.GaussTheta
import Graupel.Proof.RangeBase
open Common Common.Gauss
noncomputable section
namespace Graupel.Proof.Keep.Noise
open Classical Finset Real
open Graupel.Reshare.Range (chance chance_eq mean_each_succ)
open scoped ENNReal
variable {s : ℝ}

def dual (s : ℝ) : ℝ := 1 / (2 * π * s)
theorem dual_pos (hs : 0 < s) : 0 < dual s := by unfold dual; positivity
def wave (s y : ℝ) : ℝ := theta (dual s) y / theta (dual s) 0
theorem wave_pos (hs : 0 < s) (y : ℝ) : 0 < wave s y := div_pos (theta_pos (dual_pos hs) _) (theta_pos (dual_pos hs) _)
theorem sum_cos (hs : 0 < s) (c y : ℝ) : HasSum (fun z : ℤ => rho s (z - 0) * cos (c + 2 * π * y * z))
    (cos c * (theta (dual s) y / (dual s * √(2 * π)))) := by
  have d := dual_pos hs
  have e (n : ℤ) : Complex.exp (-π * ((2 * π * dual s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * y) * n) =
      (rho s (n - 0) : ℝ) * Complex.exp ((2 * π * y * n : ℝ) * Complex.I) := by
    rw [rho, Complex.ofReal_exp, ← Complex.exp_add, dual]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    congr 1; push_cast; field_simp; ring
  have sum : Summable fun n : ℤ => (rho s (n - 0) : ℝ) * Complex.exp ((2 * π * y * n : ℝ) * Complex.I) :=
    .of_norm (by simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos (rho_pos _ _), -Complex.ofReal_mul] using summable_rho hs 0)
  have h := theta_poisson d y
  simp only [e] at h
  have k : (0 : ℝ) < dual s * √(2 * π) := by positivity
  have t := (sum.hasSum.mul_left (Complex.exp (c * Complex.I)))
  rw [← (div_eq_iff (by exact_mod_cast k.ne')).2 (h.trans (mul_comm ..))] at t
  convert Complex.hasSum_re t using 1
  · funext z
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [← Complex.ofReal_div, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
theorem mean_cos (hs : 0 < s) {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) (c y : ℝ) :
    mean (gauss s) (fun z => .ofReal (1 + cos (c + 2 * π * y * z) * R)) = .ofReal (1 + cos c * (wave s y * R)) := by
  have T := theta_pos hs 0
  have d := dual_pos hs
  have base : theta s 0 = theta (dual s) 0 / (dual s * √(2 * π)) := by
    have := (sum_cos hs 0 0).tsum_eq
    simpa [theta] using this
  have pos (z : ℤ) : 0 ≤ 1 + cos (c + 2 * π * y * z) * R := by nlinarith [neg_one_le_cos (c + 2 * π * y * z)]
  have sum := ((summable_rho hs 0).hasSum.add ((sum_cos hs c y).mul_right R)).div_const (theta s 0)
  have e (z : ℤ) : gauss s 0 z * .ofReal (1 + cos (c + 2 * π * y * z) * R) =
      .ofReal ((rho s (z - 0) + rho s (z - 0) * cos (c + 2 * π * y * z) * R) / theta s 0) := by
    rw [gauss_apply hs.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos ..) T).le]; congr 1; ring
  rw [mean, tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun z => div_nonneg (by nlinarith [pos z, rho_pos s (z - 0)]) T.le)
    sum.summable, sum.tsum_eq, add_div, ← theta, div_self T.ne', base, wave]
  have := (theta_pos d 0).ne'
  congr 2; field_simp
theorem wave_le (hs : 0 < s) (y : ℝ) : wave s y ≤ 1 := by
  have := (mean_cos hs zero_le_one le_rfl 0 y).ge.trans (mean_le (c := .ofReal 2) _ fun z _ =>
    ENNReal.ofReal_le_ofReal (by linarith [cos_le_one (0 + 2 * π * y * z)]))
  rw [ENNReal.ofReal_le_ofReal_iff zero_le_two, cos_zero] at this
  linarith
theorem mean_sum_cos (hs : 0 < s) {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    mean (each n fun _ => gauss s) (fun z => .ofReal (1 + cos (c + 2 * π * ∑ k, y k * z k))) =
      .ofReal (1 + cos c * ∏ k, wave s (y k)) := by
  induction n generalizing c with
  | zero => show mean (PMF.pure Fin.elim0) _ = _; simp
  | succ n ih =>
    rw [mean_each_succ, Fin.prod_univ_succ, ← mean_cos hs (prod_nonneg fun _ _ => (wave_pos hs _).le)
      (prod_le_one₀ (fun _ _ => (wave_pos hs _).le) fun _ _ => wave_le hs _)]
    refine congrArg _ (funext fun z => Eq.trans (congrArg _ (funext fun v => ?_)) (ih (fun k => y k.succ) _))
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    congr 3; ring
end Graupel.Proof.Keep.Noise
