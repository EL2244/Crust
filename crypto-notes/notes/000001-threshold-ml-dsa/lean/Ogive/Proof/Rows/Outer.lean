import Ogive.Proof.Rows.ClosedBase
/-! # The counts outside a window -/
noncomputable section
namespace Ogive.Ints
open Classical Common Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open One

namespace One
/-- A bound on F by an exponential in the normal value bounds its mean. -/
theorem sum_le (ρ : Row) (F : ℤ → ℝ≥0∞) (a s : ℝ)
    (h : ∀ x (U : unitInterval), F ⌊score ρ x + dither ρ.g U⌋ ≤ .ofReal (exp (a - s * x))) :
    ∑' k, ρ.normalCount 1 k * F k ≤ .ofReal (exp (a + s ^ 2 / 2)) := by
  rw [sum_eq, ← Rime.Constants.nv_exp]
  exact lintegral_mono fun x => (lintegral_mono (h x)).trans (by simp)
theorem small {x : ℝ} (h : x ≤ log 2 - 162) : ENNReal.ofReal (exp x) ≤ 1 / 2 ^ 230 := by
  have e : exp x ≤ 1 / 2 ^ 230 := by
    rw [← exp_log (show (0 : ℝ) < 1 / 2 ^ 230 by positivity), exp_le_exp, one_div, log_inv, log_pow]
    have := log_two_lt_d9
    push_cast; linarith
  refine (ENNReal.ofReal_le_ofReal e).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
end One

theorem outer : Outer := by
  intro ρ hb a b ha hb'
  have u := u_pos ρ
  have l2 := log_pos one_lt_two
  have ul : ρ.u₁ ≤ log 2 := div_le_self l2.le (one_le_pow₀ one_le_two)
  have hΛ : 0 ≤ ρ.Λ := div_nonneg (Nat.cast_nonneg _) (by positivity)
  constructor
  · have := sum_le ρ (fun k => if k < a then .ofReal (ρ.ϱ ^ k) else 0)
      (ρ.u₁ - (ρ.Λ / 3 + ρ.B ^ 2 / 2) + 18 * edge ρ a) (ρ.B + 18) fun x U => by
        obtain ⟨d0, d1⟩ := dither_mem ρ U
        split_ifs with h
        · have h1 : score ρ x + dither ρ.g U < a := Int.floor_lt.1 h
          have h2 : x < edge ρ a := not_le.1 fun c => by have := (le_score ρ hb a x).2 c; linarith
          have h3 := Int.lt_floor_add_one (score ρ x + dither ρ.g U)
          have h4 : score ρ x * ρ.u₁ = ρ.Λ / 3 + ρ.B ^ 2 / 2 + ρ.B * x := div_mul_cancel₀ _ u.ne'
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Row.ϱ, ← rpow_intCast, ← exp_mul, exp_le_exp]
          nlinarith
        · exact zero_le
    simp only [mul_ite, mul_zero] at this
    exact this.trans (small (by nlinarith))
  · have := sum_le ρ (fun k => if b ≤ k then 1 else 0) (-18 * edge ρ (b - 1)) (-18) fun x U => by
        obtain ⟨d0, d1⟩ := dither_mem ρ U
        split_ifs with h
        · have h1 : (b : ℝ) ≤ score ρ x + dither ρ.g U := Int.le_floor.1 h
          have h2 : edge ρ (b - 1) ≤ x := (le_score ρ hb _ x).1 (by push_cast; linarith)
          exact ENNReal.one_le_ofReal.2 (one_le_exp (by linarith))
        · exact zero_le
    simp only [mul_ite, mul_zero, mul_one] at this
    exact this.trans (small (by linarith))
end Ogive.Ints
