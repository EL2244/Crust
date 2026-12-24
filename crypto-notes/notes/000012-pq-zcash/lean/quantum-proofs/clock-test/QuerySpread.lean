import Mathlib
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace ClockFunnel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
structure Proj (P : E →ₗ[ℂ] E) : Prop where
  symm : P.IsSymmetric
  idem : ∀ x, P (P x) = P x

theorem Proj.pyth {P : E →ₗ[ℂ] E} (h : Proj P) (x : E) : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have := norm_add_sq (𝕜 := ℂ) (P x) (x - P x)
  rw [add_sub_cancel, h.symm, map_sub, h.idem, sub_self, inner_zero_right] at this
  simpa using this

/-- spectrum of VP + PV - PVP lies in [(p-s)/2, (p+s)/2], s = sqrt(4p - 3p^2), when PVP = pP -/
theorem spread {P V : E →ₗ[ℂ] E} (hP : Proj P) (hV : Proj V) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hPV : ∀ x, P (V (P x)) = (p : ℂ) • P x) (x : E) :
    |‖V x‖ ^ 2 - ‖V (x - P x)‖ ^ 2 - p / 2 * ‖x‖ ^ 2| ≤ √(4 * p - 3 * p ^ 2) / 2 * ‖x‖ ^ 2 := by
  have e0 := hP.pyth x
  have e1 : ‖V x‖ ^ 2 = ‖V (P x)‖ ^ 2 + 2 * (⟪V (P x), V (x - P x)⟫_ℂ).re + ‖V (x - P x)‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) (V (P x)) (V (x - P x))
    rw [← map_add, add_sub_cancel] at this; exact this
  have e2 : ‖V (P x)‖ ^ 2 = p * ‖P x‖ ^ 2 := by
    have a : ⟪V (P x), V (P x)⟫_ℂ = (p : ℂ) * ⟪P x, P x⟫_ℂ := by
      rw [hV.symm, hV.idem, hP.symm, hPV, inner_smul_right, hP.symm, hP.idem]
    have b : ∀ y : E, ‖y‖ ^ 2 = (⟪y, y⟫_ℂ).re := fun y => (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    rw [b, a, Complex.re_ofReal_mul, ← b]
  have e3 : ‖V (P x) - P (V (P x))‖ ^ 2 = (p - p ^ 2) * ‖P x‖ ^ 2 := by
    have := hP.pyth (V (P x))
    have a : ‖P (V (P x))‖ ^ 2 = p ^ 2 * ‖P x‖ ^ 2 := by
      rw [hPV, norm_smul, mul_pow]; simp
    linarith
  have e4 : ⟪V (P x), V (x - P x)⟫_ℂ = ⟪V (P x) - P (V (P x)), x - P x⟫_ℂ := by
    rw [← hV.symm, hV.idem, inner_sub_left, hP.symm (V (P x)), map_sub, hP.idem, sub_self,
      inner_zero_right, sub_zero]
  have b1 : |(⟪V (P x), V (x - P x)⟫_ℂ).re| ≤ ‖V (P x) - P (V (P x))‖ * ‖x - P x‖ := by
    rw [e4]; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have b2 : (⟪V (P x), V (x - P x)⟫_ℂ).re ^ 2 ≤ (p - p ^ 2) * (‖P x‖ ^ 2 * ‖x - P x‖ ^ 2) := by
    have := sq_le_sq' (abs_le.1 b1).1 (abs_le.1 b1).2
    rw [mul_pow, e3] at this; linarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt (by nlinarith), e1, e2, e0]
  have hA : 0 ≤ ‖P x‖ ^ 2 := by positivity
  have hB : 0 ≤ ‖x - P x‖ ^ 2 := by positivity
  generalize (⟪V (P x), V (x - P x)⟫_ℂ).re = z at *
  generalize ‖P x‖ ^ 2 = A at *
  generalize ‖x - P x‖ ^ 2 = B at *
  have e5 : p * A + 2 * z + ‖V (x - P x)‖ ^ 2 - ‖V (x - P x)‖ ^ 2 - p / 2 * (A + B) = p / 2 * (A - B) + 2 * z := by ring
  rw [e5]
  have hq : 0 ≤ p - p ^ 2 := by nlinarith
  rcases hq.eq_or_lt with hz | hpos
  · rw [← hz] at b2
    have : z = 0 := by nlinarith
    subst this
    have : 4 * p - 3 * p ^ 2 = p ^ 2 := by linarith
    rw [this]; nlinarith [mul_nonneg (sq_nonneg p) (mul_nonneg hA hB)]
  · set r := p - p ^ 2 with hr
    have e6 : (4 * p - 3 * p ^ 2) / 2 ^ 2 = p ^ 2 / 4 + r := by rw [hr]; ring
    rw [e6]
    apply le_of_mul_le_mul_left _ hpos
    have c1 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ p ^ 2 + 4 * r)
    nlinarith [sq_nonneg (r * (A - B) - p * z)]

/-- The query bound, one query, in per-point form. X = "the query is at z". -/
theorem query_step {P V X : E →ₗ[ℂ] E} (O : E ≃ₗᵢ[ℂ] E) (hP : Proj P) (hV : Proj V) (hX : Proj X)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hPV : ∀ x, P (V (P x)) = (p : ℂ) • P x)
    (hXV : ∀ x, X (V x) = V (X x)) (hXP : ∀ x, X (P x) = P (X x)) (hXO : ∀ x, X (O x) = O (X x))
    (hVO : ∀ x, V (O x) = O (V x)) (hPO : ∀ x, X x = 0 → P (O x) = O (P x)) (φ : E) :
    ‖V (O φ - P (O φ))‖ ^ 2 ≤ ‖V (φ - P φ)‖ ^ 2 + min 1 √(4 * p - 3 * p ^ 2) * ‖X φ‖ ^ 2 := by
  have split : ∀ y, ‖V (y - P y)‖ ^ 2 = ‖V (X y - P (X y))‖ ^ 2 + ‖V ((y - X y) - P (y - X y))‖ ^ 2 := by
    intro y
    rw [hX.pyth (V (y - P y)), hXV, map_sub X, hXP, ← map_sub V, map_sub P]
    congr 3; abel_nf
  rw [split (O φ), split φ, hXO, ← map_sub O, hPO (φ - X φ) (by rw [map_sub, hX.idem, sub_self]),
    ← map_sub O, hVO (φ - X φ - _), O.norm_map]
  have a := abs_le.1 (spread hP hV h0 h1 hPV (X φ))
  have b := abs_le.1 (spread hP hV h0 h1 hPV (O (X φ)))
  rw [hVO, O.norm_map, O.norm_map] at b
  have c1 := hV.pyth (O (X φ) - P (O (X φ)))
  have c2 := hP.pyth (O (X φ))
  rw [O.norm_map] at c2
  rcases min_choice 1 √(4 * p - 3 * p ^ 2) with h | h <;> rw [h]
  · nlinarith [sq_nonneg ‖V (X φ - P (X φ))‖, sq_nonneg ‖P (O (X φ))‖,
      sq_nonneg ‖O (X φ) - P (O (X φ)) - V (O (X φ) - P (O (X φ)))‖]
  · linarith [a.2, b.1]

theorem spread_le {p : ℝ} (h0 : 0 ≤ p) : √(4 * p - 3 * p ^ 2) ≤ 2 * √p := by
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]; nlinarith

end ClockFunnel
#print axioms ClockFunnel.query_step
#print axioms ClockFunnel.spread_le
