import Ml87.Glaze.JointTest.Proof.NonceMatrix
import Ml87.Glaze.Centred.JointTest.Proof.SteerFit
import Ml87.Glaze.Steps.Witness.KeyCheck
-- A copy of `Glaze.Centred.JointTest.Witness.Nonce` at the constants of ML-DSA-87.
/-! # The premises on an honest signer can be met -/
noncomputable section
namespace JointTest.Witness
open Finset Glaze Glaze.Witness JointTest.Proof
open Common hiding Vec

/-- Some matrix has even cosets at the widths `√32 · 941` and 941. -/
theorem good_exists : ∃ A, Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A := by
  by_contra h
  push Not at h
  have g : mean (Common.unif Mat) (fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) ≤ 1 / 2 ^ 290 := goodMatrices
  simp only [h, not_false_eq_true, ind_true, mean_const] at g
  exact absurd g (not_le.2 (ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact one_lt_pow₀ ENNReal.one_lt_two (by norm_num))))

/-- A rest of fifteen constant polynomials, with figures near those of the row 8 of 8 of `Ml87/Glaze` and the size of a rest at the widths 1 and 0.663.
No row here has these numbers. -/
def rowRest : Checked 15 where
  poly p := const (if p.val < 7 then 16 else 11)
  kappa := const 0.005
  dev p := if p.val < 7 then 37123 else 6613
  round := 16
  reserve := 1200 ^ 2 / 6613 ^ 2
  len := 0.0468
/-- A challenge of 60 signs. -/
def chal : Chal := fun k => if k.val < 60 then (if k.val * k.val % 90 < 50 then 1 else -1) else 0
theorem chal_fit : Fit chal := by unfold Fit chal; decide +kernel
theorem avgc (t : ℝ) : Glaze.avg (fun _ => t) = t := by simp [Glaze.avg]
theorem row_passes : rowRest.InRange ∧ Passes rowRest 60 54.9 := by
  have hk : rowRest.kappaSq = fun _ => 0.005 ^ 2 := funext fun j => by
    simp only [Checked.kappaSq, rowRest, value_const, Complex.ofReal_re]
  have hl : rowRest.load = fun _ => 7 * (16 ^ 2 / 37123 ^ 2) + 8 * (11 ^ 2 / 6613 ^ 2) := funext fun j => by
    simp only [Checked.load, rowRest, value_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [Fin.sum_univ_succ]
    ring
  refine ⟨⟨fun p => ?_, ?_, ?_, ?_⟩, selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_⟩
  · simp only [rowRest]; split_ifs <;> norm_num
  · simp only [rowRest]; norm_num
  · simp only [rowRest]; norm_num
  · simp only [rowRest]; norm_num
  · simp only [rowRest, value_const, Complex.ofReal_re]; norm_num
  · rw [hk, hl]; simp only [rowRest]; norm_num
  · rw [hk, avgc, sd_const]; simp only [rowRest]; norm_num

/-- At a good matrix of ML-DSA-87, a rest of fifteen nonzero polynomials with `B = 0.0468` and the deviations 37,123 and 6,613 is
honest at an admissible challenge of 60 signs, with `η = 2⁻¹¹⁰`. -/
def HonestMet : Prop := Fit chal ∧ ∃ A, Honest (images A) (1 / 2 ^ 110) (rowRest.party fun i => (chal i : ℝ))
theorem honest_met : HonestMet := by
  obtain ⟨A, hA⟩ := good_exists
  refine ⟨chal_fit, A, (checks _ _ _ 60 54.9 A rowRest _ (by positivity) (by norm_num) (by norm_num) hA row_passes.1 (fun i => ?_)
    row_passes.2 (fit_admissible' chal_fit)).1⟩
  simp only [rowRest]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_num

end JointTest.Witness
