import Flurry.Proof.PoolWide
import HelpedWhiteout.Proof.RowsCertFew
import HelpedWhiteout.Proof.RowsCertMany
/-! # Images of wide pairs are near uniform, at any widths with a certificate -/
noncomputable section
namespace HelpedWhiteout.Rows
open Common Flurry.Pool Smoothing
set_option exponentiation.threshold 600

theorem evens_of {s1 s2 : ℚ} (h1 : 200 ≤ s1) (h2 : 200 ≤ s2) (c : certified (2 * s1 ^ 2) (2 * s2 ^ 2) 440 = true) :
    Evens (1 / 2 ^ 220) s1 s2 := by
  have g1 : (200 : ℝ) ≤ s1 := by exact_mod_cast h1
  have g2 : (200 : ℝ) ≤ s2 := by exact_mod_cast h2
  have m := (mean_eps_le (v1 := 2 * (s1 : ℝ) ^ 2) (v2 := 2 * (s2 : ℝ) ^ 2) (by positivity)).trans (by
    have := certified_sound (by positivity) (by positivity) c
    push_cast at this; exact this)
  have e0 := fun A => epsA_nonneg A (v1 := 2 * (s1 : ℝ) ^ 2) (v2 := 2 * (s2 : ℝ) ^ 2) (by positivity) (by positivity)
  have m' : mean (unif Common.Mat) (fun A => .ofReal (epsA A (2 * (s1 : ℝ) ^ 2) (2 * (s2 : ℝ) ^ 2))) ≤ .ofReal (1 / 2 ^ 440) :=
    mean_ofReal_le (α := Smoothing.Mat) e0 m
  have b := band_pow
  have b0 := pow_pos band_pos 2816
  have one (A : Common.Mat) : ENNReal.ofReal (statDist (image A <$> gauss₂ s1 s2) (unif _)) ≤
      .ofReal (1 / 2 ^ 221 + 1 / 2 ^ 260) + .ofReal (2 ^ 217 * (1 + 1 / 2 ^ 480)) *
        .ofReal (epsA A (2 * (s1 : ℝ) ^ 2) (2 * (s2 : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (e0 A))]
    refine ENNReal.ofReal_le_ofReal ((dist_le g1 g2 A (l := 1 / 2 ^ 219) (by positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_right b (show 0 ≤ 1 + epsA A (2 * (s1 : ℝ) ^ 2) (2 * (s2 : ℝ) ^ 2) by linarith [e0 A])
    generalize epsA A (2 * (s1 : ℝ) ^ 2) (2 * (s2 : ℝ) ^ 2) = x at *
    generalize band ^ 2816 * (1 + x) = y at *
    rw [show (y - 1) / (4 * (1 / 2 ^ 219)) = 2 ^ 217 * (y - 1) by ring]
    have : (2 : ℝ) ^ 217 * (1 / 2 ^ 480) ≤ 1 / 2 ^ 260 := by norm_num
    have : (1 : ℝ) / 2 ^ 219 / 4 = 1 / 2 ^ 221 := by norm_num
    linarith
  refine (mean_mono _ fun A _ => one A).trans ?_
  rw [mean_add, mean_const, mean_mul]
  refine (add_le_add le_rfl (mul_le_mul_right m' _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem evens_few : Evens (1 / 2 ^ 220) 2796 1785 := by
  simpa only [Rat.cast_ofNat] using evens_of (by norm_num) (by norm_num) certFew
theorem evens_many : Evens (1 / 2 ^ 220) 3959 1267 := by
  simpa only [Rat.cast_ofNat] using evens_of (by norm_num) (by norm_num) certMany
end HelpedWhiteout.Rows
