import Glaze.Witness.KeyCheck
import Glaze.Finer.JointTest.Proof.NonceMatrix
import Glaze.Centred.JointTest.Proof.SteerFit
-- A copy of `JointTest.Witness.Nonce` for lists of rows, files and three widths.
/-! # The premises on an honest signer can be met -/
noncomputable section
namespace JointTest.Witness
open Finset Glaze Glaze.Witness JointTest.Proof
open Common hiding Vec

/-- Some matrix has even cosets at the widths `√32 · 1183` and 1183. -/
theorem good_exists : ∃ A, Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A := by
  by_contra h
  push Not at h
  have g : mean (Common.unif Mat) (fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) ≤ 1 / 2 ^ 219 := goodMatrices
  simp only [h, not_false_eq_true, ind_true, mean_const] at g
  exact absurd g (not_le.2 (ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact one_lt_pow₀ ENNReal.one_lt_two (by norm_num))))

theorem fit_challenge : Fit challenge := by
  unfold Fit; decide +kernel

/-- At a good matrix of ML-DSA-65, a rest of eleven nonzero polynomials with `B = 0.089` and the deviations 40,658 and 7,247 is
honest at an admissible challenge of 49 signs, with `η = 2⁻¹¹⁰`. -/
def HonestMet : Prop := Fit challenge ∧ ∃ A, Honest (images A) (1 / 2 ^ 110) (rowRest.party (real challenge))
theorem honest_met : HonestMet := by
  obtain ⟨A, hA⟩ := good_exists
  have p := row_passes
  refine ⟨fit_challenge, A, (checks _ _ _ 49 44.76 A rowRest _ (by positivity) (by norm_num) (by norm_num) hA p.1 (fun i => ?_)
    ⟨p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2.1⟩ challenge_admissible.2.2).1⟩
  simp only [rowRest]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_num

end JointTest.Witness
