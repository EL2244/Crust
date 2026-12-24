import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.Signer.WCSpec
noncomputable section
namespace Graupel.Proof.Signer.W.Chain.Dither
open Classical Function Common
open scoped ENNReal
open MeasureTheory ProbabilityTheory
open Graupel (RealPair)
open Graupel.Proof.Figures (gaussAt dens)

theorem mix_apply {Y β : Type} [MeasurableSpace Y] [Inhabited β] [Countable β] (ν : Measure Y) [IsProbabilityMeasure ν]
    {K : Y → PMF β} (h : ∀ b, Measurable fun y => K y b) (b : β) : mix ν K b = ∫⁻ y, K y b ∂ν := by
  have e : ∑' b, ∫⁻ y, K y b ∂ν = 1 := by
    rw [← lintegral_tsum fun b => (h b).aemeasurable]; simp [PMF.tsum_coe]
  exact congrArg (fun p : PMF β => p b) (dif_pos e)

def lattice : ℝ := (1 + Gauss.delta 3) ^ 2816
theorem gauss_ge {s : ℝ} (hs : 3 ≤ s) (u : ℝ) (z : ℤ) :
    .ofReal (dens s (z - u)) ≤ .ofReal (1 + Gauss.delta 3) * gauss s u z := by
  have s0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hθ := (Gauss.theta_mem (by norm_num : (0 : ℝ) < 3) hs u).2
  have tp := Gauss.theta_pos s0 u
  have c : 0 < s * √(2 * Real.pi) := by positivity
  have dn : 0 ≤ Gauss.delta 3 := Gauss.delta_nonneg 3
  rw [gauss_dens s0, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  rw [mul_div_assoc', le_div_iff₀ tp]
  nlinarith
theorem lattice_le : lattice ≤ 1 + 1 / 2 ^ 240 := by
  have hd : Gauss.delta 3 ≤ (2 : ℝ) ^ (-(253 : ℝ)) := by
    refine Gauss.delta_le_rpow (by norm_num) ?_ ?_
    · nlinarith [Real.pi_gt_three]
    · have := Real.log_two_lt_d9
      have hp : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2
      nlinarith
  have d0 := Gauss.delta_nonneg 3
  have e253 : (2 : ℝ) ^ (-(253 : ℝ)) = 1 / 2 ^ 253 := by
    rw [Real.rpow_neg (by norm_num), one_div]; norm_num
  rw [e253] at hd
  have x0 : 2816 * Gauss.delta 3 ≤ 1 / 2 ^ 241 := by
    calc 2816 * Gauss.delta 3 ≤ 2816 * (1 / 2 ^ 253) := by gcongr
      _ ≤ 1 / 2 ^ 241 := by norm_num
  have t0 : 0 ≤ 2816 * Gauss.delta 3 := by positivity
  have h1 : lattice ≤ Real.exp (2816 * Gauss.delta 3) := by
    rw [lattice, show (2816 : ℝ) * Gauss.delta 3 = ((2816 : ℕ) : ℝ) * Gauss.delta 3 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (Gauss.delta 3)]) 2816
  have tl : 2816 * Gauss.delta 3 < 1 := lt_of_le_of_lt x0 (by norm_num)
  have h2 : Real.exp (2816 * Gauss.delta 3) ≤ 1 / (1 - 2816 * Gauss.delta 3) := by
    have e := Real.add_one_le_exp (-(2816 * Gauss.delta 3))
    rw [le_div_iff₀ (by linarith)]
    have := Real.exp_pos (2816 * Gauss.delta 3)
    calc Real.exp (2816 * Gauss.delta 3) * (1 - 2816 * Gauss.delta 3)
        ≤ Real.exp (2816 * Gauss.delta 3) * Real.exp (-(2816 * Gauss.delta 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) this.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 1 / (1 - 2816 * Gauss.delta 3) ≤ 1 + 2 * (2816 * Gauss.delta 3) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : 1 + 2 * (2816 * Gauss.delta 3) ≤ 1 + 1 / 2 ^ 240 := by
    have : 2 * (1 / 2 ^ 241 : ℝ) = 1 / 2 ^ 240 := by norm_num
    linarith
  linarith
end Graupel.Proof.Signer.W.Chain.Dither
