import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.SampLaw
import Ml87.Glaze.Rime.Proof.Figures.Samp
-- A copy of `Rime.Mldsa87.Proof.Figures.Samp`, cut to what is used here, with no constant changed.
open Common Shared
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Function Shared.GamesRime Rime.Mldsa87.Samp Real
open Rime.Lemmas.Sampler (blk ladder PV bound)
open Rime.Lemmas.Sampler.Hop (PV_nonneg)
open scoped ENNReal

def voidCap : ℝ := 2 ^ (-119 : ℤ)

theorem sampLaw_le {v₁ v₂ : ℕ × ℕ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 7616) (x : Pair) :
    sampLaw v₁ v₂ x ≤ .ofReal (1 / (1 - voidCap)) * (unif Strings).map (gaussianSample v₁ v₂) (some x) := by
  set μ := (unif Strings).map (gaussianSample v₁ v₂)
  have hv : μ.toOuterMeasure {y | ¬ (y.isSome = true)} ≤ .ofReal voidCap := by
    rw [show {y : Option Pair | ¬ (y.isSome = true)} = {none} by ext y; cases y <;> simp, PMF.toOuterMeasure_apply_singleton]
    exact none_le hM
  have h1 : voidCap < 1 := by unfold voidCap; norm_num
  have h0 : 0 ≤ voidCap := by unfold voidCap; positivity
  change (given μ (·.isSome)).map (·.getD 0) x ≤ _
  clear_value μ
  rw [PMF.map_apply, tsum_eq_single (some x) fun y hy => ?_]
  · simpa using given_le hv h0 h1 (some x)
  · cases y with
    | none =>
      have : given μ (·.isSome) none = 0 := by
        by_contra h; simpa using given_support hv h1 none h
      rw [this, ite_self]
    | some y => exact if_neg fun h => hy (by rw [h]; rfl)

theorem void_pow : (1 / (1 - voidCap)) ^ (16384 : ℝ) ≤ exp (16383 * 2 ^ (-118.1 : ℝ)) := by
  have h1 : 1 / (1 - voidCap) ≤ exp (1.01 * voidCap) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold voidCap; rw [div_le_iff₀ (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (-118.5 : ℝ) ≤ 2 ^ (-118.1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-118.5 : ℝ) = 2 ^ (-119 : ℤ) * √2 := by
    rw [sqrt_eq_rpow, ← rpow_intCast, ← rpow_add two_pos]; norm_num
  have h4 : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  refine (rpow_le_rpow (by unfold voidCap; norm_num) h1 (by norm_num)).trans ?_
  rw [← exp_mul]
  refine exp_le_exp.2 ?_
  have h5 : (2 : ℝ) ^ (-119 : ℤ) * 1.4 ≤ 2 ^ (-118.1 : ℝ) :=
    (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h3 ▸ h2)
  unfold voidCap
  have : (0 : ℝ) < 2 ^ (-119 : ℤ) := by positivity
  nlinarith

end Rime.Mldsa87.Constants
