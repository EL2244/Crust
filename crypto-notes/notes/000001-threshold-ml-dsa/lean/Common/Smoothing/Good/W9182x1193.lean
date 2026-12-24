import Common.Smoothing.Proof.Image
/-! # Smoothing at the variances `9182 ^ 2` and `1193 ^ 2` -/
namespace Common.Smoothing
open Finset

open Classical in
theorem good_9182_1193 :
    (#{A : Mat | ¬ Good (9182 ^ 2) (1193 ^ 2) A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  good_of_certified (9182 ^ 2) (1193 ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
