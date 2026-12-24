import Moulin.Proof.Renyi.HTabSpec
import Moulin.Proof.Renyi.HermMehlerPt2

open Finset

namespace Moulin.Proof.Renyi.H

namespace Hlaw

lemma law_E (f : ℝ → ℝ) : law.E f = ∑ ω : Om, 1 / 2 ^ 17 * f (law.val ω) := rfl

lemma c_sq (y : ℝ) (k : ℕ) : law.c rho k ^ 2 * y ^ k =
    ∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 34 * ((y * rho ^ 2) ^ k * h k (law.val ω) * h k (law.val ω')) := by
  rw [Law.c, law_E, mul_pow, pow_two (∑ ω : Om, 1 / 2 ^ 17 * h k (law.val ω)), Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  ring

end Hlaw

theorem specMehlerSum : SpecMehlerSum := by
  intro y hy hz
  have hz0 : 0 ≤ y * rho ^ 2 := mul_nonneg hy (sq_nonneg _)
  have hs : HasSum (fun k => ∑ ω : Om, ∑ ω' : Om,
      1 / 2 ^ 34 * ((y * rho ^ 2) ^ k * h k (law.val ω) * h k (law.val ω')))
      (∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 34 * mehler (y * rho ^ 2) (law.val ω) (law.val ω')) :=
    hasSum_sum fun ω _ => hasSum_sum fun ω' _ =>
      (herm_mehler _ _ _ hz0 hz).mul_left _
  convert hs using 1
  funext k
  exact Hlaw.c_sq y k

end Moulin.Proof.Renyi.H
