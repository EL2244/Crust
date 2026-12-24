import Common.Smoothing.Proof.Image
/-! # Smoothing at the variances `123000 ^ 2 * (9 / 10) / 230` and `20800 ^ 2 * (9 / 10) / 230` -/
namespace Common.Smoothing
open Finset

open Classical in
theorem good_123000_20800_230 :
    (#{A : Mat | ¬ Good (123000 ^ 2 * (9 / 10) / 230) (20800 ^ 2 * (9 / 10) / 230) A} : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / 2 ^ 200 :=
  good_of_certified (123000 ^ 2 * (9 / 10) / 230) (20800 ^ 2 * (9 / 10) / 230) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
