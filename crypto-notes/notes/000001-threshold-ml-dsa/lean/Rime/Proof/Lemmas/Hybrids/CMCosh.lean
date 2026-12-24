import Rime.Proof.Lemmas.Hybrids.CDefs

open Finset Matrix
open scoped BigOperators

namespace Rime.Lemmas.Hybrids.C
open Rime.Lemmas.SampleInBall (ball weight mem_ball card_ball ball_nonempty sum_ball_prod support_mem_powersetCard)
open Common.Smoothing (nega rmul)

lemma psi_pos_eq {u : ℝ} (hu : u ≠ 0) : psi u = 2 * (Real.cosh u - 1) / u ^ 2 := by
  unfold psi; rw [if_neg hu]

lemma one_le_psi (u : ℝ) : 1 ≤ psi u := by
  unfold psi
  split_ifs with h
  · exact le_rfl
  · have hu2 : 0 < u ^ 2 := by positivity
    rw [le_div_iff₀ hu2]
    have : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
      have h1 := sum_le_hasSum (Finset.range 2) (fun n _ => by rw [pow_mul]; positivity) (Real.hasSum_cosh u)
      norm_num [Finset.sum_range_succ] at h1
      linarith
    linarith

lemma cosh_le_psi {y U : ℝ} (hy : |y| ≤ U) : Real.cosh y ≤ 1 + psi U * y ^ 2 / 2 := by
  rcases eq_or_ne U 0 with rfl | hU
  · have : y = 0 := abs_nonpos_iff.1 hy
    subst this; simp
  have hU0 : 0 < U := lt_of_le_of_ne ((abs_nonneg y).trans hy) (Ne.symm hU)
  have hU2 : 0 < U ^ 2 := by positivity
  set l := y ^ 2 / U ^ 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one hU2]
    nlinarith [abs_nonneg y, sq_abs y]
  have := SampleInBall.cosh_le_interp y U l hl0 hl1 (by rw [hl]; field_simp)
  rw [psi_pos_eq hU]
  have e : 1 + 2 * (Real.cosh U - 1) / U ^ 2 * y ^ 2 / 2 = (1 - l) + l * Real.cosh U := by
    rw [hl]; field_simp; ring
  rw [e]; exact this

end Rime.Lemmas.Hybrids.C
