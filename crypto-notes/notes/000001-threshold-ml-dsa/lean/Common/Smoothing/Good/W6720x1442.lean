import Common.Smoothing.Proof.Image
/-! # Smoothing at the variances `6720 ^ 2` and `1442 ^ 2` -/
namespace Common.Smoothing
open Finset

open Classical in
theorem good_6720_1442 :
    (#{A : Mat | ¬ Good (6720 ^ 2) (1442 ^ 2) A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  good_of_certified (6720 ^ 2) (1442 ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
