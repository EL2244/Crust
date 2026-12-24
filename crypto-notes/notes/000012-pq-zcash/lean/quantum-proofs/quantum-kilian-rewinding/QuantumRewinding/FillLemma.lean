import QuantumRewinding.FillGames
/-! The parameters of the fill lemma. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The parameters of the fill lemma: J epochs, window n, C turns. -/
structure GPar (ν ζ N t : ℝ) (J n C : ℕ) : Prop where
  ν0 : 0 ≤ ν
  ζ0 : 0 < ζ
  ζ1 : ζ ≤ 1
  t1 : 1 ≤ t
  tN : t ≤ N
  epochs : 2 * t / ζ ≤ (5 / 4) ^ J
  window : 66 * (ν + 8 / 7) * J * N / ζ ≤ n
  turns : (3 / 4) ^ C ≤ ζ / (9 * J)

namespace GPar
variable {ν ζ N t : ℝ} {J n C : ℕ} (p : GPar ν ζ N t J n C)
include p
theorem J0 : 0 < J := by
  rcases Nat.eq_zero_or_pos J with e | e
  · have := p.turns; rw [e] at this; simp at this
    exact absurd this (not_le.2 (by positivity))
  · exact e
theorem win' : 66 * (ν + 8 / 7) * (J * N) ≤ n * ζ := by
  have := p.window; rw [div_le_iff₀ p.ζ0] at this; linarith
theorem JN : (1 : ℝ) ≤ J * N :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast p.J0) (p.t1.trans p.tN)
theorem two : 2 ≤ n := by
  have a := p.win'
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (2 : ℝ) ≤ n := by nlinarith [p.JN, p.ν0, p.ζ1, mul_nonneg p.ν0 (zero_le_one.trans p.JN)]
  exact_mod_cast this
theorem res : 2 * (ν + 8 / 7) * (Real.pi / (2 * n)) ≤ ζ / (3 * J * N) / 7 := by
  have n0 : (0 : ℝ) < n := by have := p.two; positivity
  have j := p.JN
  have e : 2 * (ν + 8 / 7) * (Real.pi / (2 * n)) = Real.pi * (ν + 8 / 7) / n := by field_simp
  rw [e, div_div, div_le_div_iff₀ n0 (by linarith)]
  have h : 0 ≤ (ν + 8 / 7) * (J * N) := mul_nonneg (by linarith [p.ν0]) (by linarith)
  nlinarith [p.win', mul_le_mul_of_nonneg_right Real.pi_lt_d4.le h]
end GPar

end QuantumRewinding
