import Common.Smoothing.Proof.Image
/-! # Smoothing at the variances `9716 ^ 2` and `1050 ^ 2` -/
namespace Common.Smoothing
open Finset

open Classical in
theorem good_9716_1050 :
    (#{A : Mat | ¬ Good (9716 ^ 2) (1050 ^ 2) A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  good_of_certified (9716 ^ 2) (1050 ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
