import Rime.Estimates.Proof.Sessions.Plan
import Rime.Proof.Figures.SampMask
open Common Common.Hop Rime.Constants
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Rime.Lemmas.Sampler Real
theorem maskS_le {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) : maskS qM 80 b ≤ exp (b ^ 2 / 2 ^ 116) := by
  have hb : (b : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h'
  have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  refine (Lemmas.Sampler.maskS_le qM 80 b (by norm_num [qM]) (by omega) (by norm_num [qM]) ?_).trans (le_trans ?_ (add_one_le_exp _))
  · rw [div_le_one (by positivity)]; unfold qM; push_cast; nlinarith
  · have e : 2 ^ 80 % qM = 489402 := by norm_num [qM]
    rw [e]; unfold qM
    have c : (b : ℝ) ^ 3 ≤ 2 ^ 40 * b ^ 2 := by rw [pow_succ, mul_comm]; gcongr
    have s : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
    norm_num at c ⊢
    linarith
theorem mask_le {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) (m : ℕ) : Rest.Share.maskMoment b ^ (m / b : ℝ) ≤ exp (1280 * m * b / 2 ^ 116) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : Rest.Share.maskMoment b = maskS qM 80 b ^ 1280 := by
    have : Hop.moment b Rest.Share.maskLaw (unif _) 1 = Constants.moment b ((unif (Fin 99 → Block)).map maskOf) (unif _) := by
      simp only [Hop.moment, Constants.moment, Rest.Share.maskLaw, Pi.one_apply, mul_one]
    rw [Rest.Share.maskMoment, this, moment_of_prod hb.le _ (fun r : Fq => .ofReal (maskLaw qM 80 r.val)) mask_apply, ZMod.card,
      moment_one' q rfl 80 b hb.le, ENNReal.toReal_pow, ENNReal.toReal_ofReal (maskS_nonneg _ _ _)]
  rw [e]
  refine (rpow_le_rpow (pow_nonneg (maskS_nonneg _ _ _) _) (pow_le_pow_left₀ (maskS_nonneg _ _ _) (maskS_le h h') _)
    (by positivity)).trans (le_of_eq ?_)
  rw [← exp_nat_mul, ← exp_mul]; congr 1; field_simp; push_cast; ring
end Rime.Estimates.Bound
