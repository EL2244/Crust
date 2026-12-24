import Common.Smoothing.Proof.Image
/-! # Smoothing at the variances `4245 ^ 2` and `2963 ^ 2` -/
namespace Common.Smoothing
open Finset

open Classical in
theorem good_4245_2963 :
    (#{A : Mat | ¬ Good (4245 ^ 2) (2963 ^ 2) A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  good_of_certified (4245 ^ 2) (2963 ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
