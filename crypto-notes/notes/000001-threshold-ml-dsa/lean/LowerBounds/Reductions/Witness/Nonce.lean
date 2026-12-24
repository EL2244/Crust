import LowerBounds.Reductions.Proof.Nonce
/-! # Witness and control for the count of nonces

A nonce can end in the stock set. If all of the nonce's mass sits there, the bound fails, so the premise on the spread of
`A y` is needed. -/
noncomputable section
namespace LowerBounds.Reductions.Witness
open Common
open scoped ENNReal

/-- Under the zero key the zero nonce ends in the stock set, for every hash function. -/
theorem zero_inside (H a mu) : EndsInside H a (0, 0) mu 0 := by
  have l0 : lowBits 0 = 0 := funext fun _ => by show (decompose 0).2 = 0; decide +kernel
  have h0 : highBits 0 = 0 := funext fun _ => by rewrite [highBits_form]; show useHint false 0 = 0; decide +kernel
  have m5 : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  have m6 : modq (0 : Vec 6 ℤ) = 0 := funext fun _ => Int.cast_zero
  have t0 : image a.2 (0, 0) = 0 := by simp only [image, m5, m6, app_zero, add_zero]
  have s0 : scaleUp (high 0) = 0 := by
    have := scaleUp_high_add_low 0
    rwa [show low 0 = 0 from funext fun _ => by rewrite [low_form]; show modpm (0 : Fq).val 8192 = 0; decide +kernel, m6, add_zero] at this
  have p : ∀ ct, point H (a, image a.2 (0, 0)) ⟨ct, 0, fun _ => false⟩ = 0 := fun ct => by
    rw [← h0]; funext i; simp only [point, t0, s0, app_zero, scale_zero, sub_zero]; rfl
  refine ⟨⟨take 48 (H (mu ++ w1Encode 0)), 0, fun _ => false⟩, by simp only [m5, scale_zero, add_zero], by rw [p], ?_⟩
  have p' := p (take 48 (H (mu ++ w1Encode 0)))
  rw [t0] at p'
  simp only [InStockSet, p', t0, app_zero, scale_zero, sub_zero, l0, h0, centred_zero, size_zero]
  exact ⟨by norm_num, by norm_num, trivial, by simp [weight]⟩

/-- Control: a nonce that is always zero ends in the stock set with certainty. -/
theorem spread_needed (H a mu) : ¬ chance (PMF.pure 0) (EndsInside H a (0, 0) mu) ≤ (1 + 0) * (3157 / 10000) := by
  rw [chance_eq, mean_pure, ind_pos (zero_inside H a mu), add_zero, one_mul, not_le, ENNReal.div_lt_iff (by simp) (by simp)]
  norm_num

end LowerBounds.Reductions.Witness
