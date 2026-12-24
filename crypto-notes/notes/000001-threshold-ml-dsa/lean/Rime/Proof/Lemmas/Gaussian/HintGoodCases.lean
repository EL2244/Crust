import Rime.Proof.Lemmas.Gaussian.HintGoodDD
import Rime.Proof.Lemmas.Gaussian.HintGoodNum

open Real

namespace Rime.Lemmas.GaussianHints.Good
open Rime.Lemmas.Ring

theorem d_total : total 6 5 1400 d1 d2 ≤ 1 / 2 ^ 353 := by decide +kernel

theorem sq_sqrt_mul (a b : ℝ) (ha : 0 ≤ a) : (√a * b) ^ 2 = a * b ^ 2 := by
  rw [mul_pow, Real.sq_sqrt ha]

theorem good65_1183 :
    prA 6 5 (fun A => ¬ Good (Abar A) (blk 6 5 (√32 * 1183) 1183) ((2 : ℝ) ^ (-110 : ℤ))) ≤ 2⁻¹ ^ 219 :=
  share_of_cert (by positivity) (by norm_num) le_rfl le_rfl
    (by rw [sq_sqrt_mul _ _ (by norm_num)]; norm_num : (√32 * 1183 : ℝ) ^ 2 = ((44783648 : ℚ) : ℝ))
    (by norm_num : (1183 : ℝ) ^ 2 = ((1399489 : ℚ) : ℝ)) d1_ok d2_ok d_total (a := 219) (b := 110) (by norm_num)

end Rime.Lemmas.GaussianHints.Good
