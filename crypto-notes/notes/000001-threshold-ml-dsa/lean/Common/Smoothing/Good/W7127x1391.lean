import Common.Smoothing.Proof.Image
/-! # Smoothing at the variances `7127 ^ 2` and `1391 ^ 2` -/
namespace Common.Smoothing
open Finset

open Classical in
theorem good_7127_1391 :
    (#{A : Mat | ¬ Good (7127 ^ 2) (1391 ^ 2) A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  good_of_certified (7127 ^ 2) (1391 ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
