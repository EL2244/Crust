import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Masked.Proof.Sessions.PlanSpec
import Rime.Mldsa87.Proof.Figures.Mask
open Common Common.Hop Rime.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Shared.GamesRime Rime.Lemmas.Sampler Real
theorem mask_le {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) (m : ℕ) : Share.maskMoment b ^ (m / b : ℝ) ≤ exp (1792 * m * b / 2 ^ 116) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : Share.maskMoment b = maskS qM 80 b ^ 1792 := by
    have : Hop.moment b Share.maskLaw (unif _) 1 = Constants.moment b maskLaw (unif _) := by
      simp only [Hop.moment, Constants.moment, Share.maskLaw, maskLaw, Pi.one_apply, mul_one]
    rw [Share.maskMoment, this, Constants.mask_moment_eq hb.le,
      ENNReal.toReal_ofReal (pow_nonneg (maskS_nonneg _ _ _) _)]
  rw [e]
  refine (rpow_le_rpow (pow_nonneg (maskS_nonneg _ _ _) _)
    (pow_le_pow_left₀ (maskS_nonneg _ _ _) (Bound.maskS_le h h') _) (by positivity)).trans (le_of_eq ?_)
  rw [← exp_nat_mul, ← exp_mul]; congr 1; field_simp; push_cast; ring
end Rime.Mldsa87.MaskedForm.Bound
