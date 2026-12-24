import Common.OracleGames.Statement.Tools
/-! # Steps in root form join -/
namespace Common
theorem chains : Chains := by
  refine ⟨fun a b e h => ?_, fun a b c x x' e e' hb hc he hx h h' => ?_, fun a b b' x x' e e' h hx h' => ?_,
    fun a b x e ha h => ?_⟩
  · simpa [Near] using Real.sqrt_le_sqrt h
  · unfold Near at *
    have key : √(b + e) ≤ √(c + (e + e')) + x' := by
      have u0 := Real.sqrt_nonneg (c + e'); have w0 := Real.sqrt_nonneg (c + (e + e'))
      have uw : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
      have b2 : b ≤ (√(c + e') + x') ^ 2 := by
        rw [← Real.sq_sqrt hb]; exact pow_le_pow_left₀ (Real.sqrt_nonneg b) h' 2
      have u2 := Real.sq_sqrt hc; have w2 := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith)
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right uw hx]
    linarith
  · unfold Near at *
    linarith [Real.sqrt_le_sqrt h]
  · rw [← Real.sq_sqrt ha]; exact pow_le_pow_left₀ (Real.sqrt_nonneg a) h 2
end Common
