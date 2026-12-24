import Ml87.ShortLived.Proof.AnsweredIdeal
import Ml87.ShortLived.Proof.AnsweredIdealWraps
import Ml87.ShortLived.Proof.EnvReal
-- A copy of `ShortLived.Proof.AnsweredTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bound in which only answered sessions count, from the guess -/
noncomputable section
namespace ShortLived.Answered
open Common ShortLived Finset

theorem boundRules_of (hG : Guess) : BoundRules := by
  intro S W eS μ fit 𝒜 w v hw hv
  refine (hG S W eS μ fit 𝒜).trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  obtain ⟨a, b, c⟩ := wraps S i w 𝒜 v
  have h1 := Env.Plan.realHalfRules S W eS μ fit _ apartTest (noting (skip i 𝒜)) 0 (8 * w + 2) v a (b hw) (c hv)
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have h2 := mul_le_mul_of_nonneg_left (unset S W (skip i 𝒜)) k0
  have h3 := ideal S W eS μ fit (skip i 𝒜)
  rw [show 4 * S.cap + (8 * w + 2) + 4 = 4 * S.cap + 8 * w + 6 by omega, Nat.cast_zero, mul_zero, zero_mul, zero_add] at h1
  unfold latticeAt
  linarith
theorem bound_of (hG : Guess) : Bound := by
  intro S W eS μ fit 𝒜 q w hq hw
  have hv : (Rules.counted q).Bounds Move.isHash 𝒜 := (Hop.rulesMeet _ _ _ _ Move.isHash).1 𝒜 q fun a => Prog.Calls.law (hq a)
  refine (boundRules_of hG S W eS μ fit 𝒜 w _ hw hv).trans_eq (congrArg (side S W eS μ · 𝒜) ?_)
  simp only [Rules.counted]
  push_cast
  ring
end ShortLived.Answered
