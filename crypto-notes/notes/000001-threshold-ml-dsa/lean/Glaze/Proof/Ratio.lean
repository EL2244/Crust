import Glaze.Statement.Attempt

/-! # Glaze, lemma 5 (c): weights near one, divided by their mean -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory Real

/-- Weights within `b` of one, divided by their mean. -/
lemma near_of_bound {Y : Type} [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] {w : Y → ℝ} {b : ℝ}
    (hw : Measurable w) (hb : b < 1) (h : ∀ y, |w y - 1| ≤ b) :
    |∫ z, w z ∂Q - 1| ≤ b ∧ ∫ y, w y / ∫ z, w z ∂Q ∂Q = 1 ∧ (∀ y, |w y / ∫ z, w z ∂Q - 1| ≤ 2 * b / (1 - b)) ∧
    ∫ y, (w y / ∫ z, w z ∂Q - 1) ^ 2 ∂Q ≤ b ^ 2 / (1 - b) ^ 2 := by
  have i1 : Integrable (fun y => w y - 1) Q :=
    Integrable.of_bound (hw.sub_const 1).aestronglyMeasurable b (.of_forall fun y => h y)
  have iw : Integrable w Q := (i1.add (integrable_const 1)).congr (.of_forall fun y => by simp)
  have i2 : Integrable (fun y => (w y - 1) ^ 2) Q :=
    Integrable.of_bound ((hw.sub_const 1).pow_const 2).aestronglyMeasurable (b ^ 2) (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h y) 2)
  set m := ∫ z, w z ∂Q with hm
  have e1 : ∫ y, (w y - 1) ∂Q = m - 1 := by rw [integral_sub iw (integrable_const 1)]; simp [hm]
  have hm1 : |m - 1| ≤ b := by
    rw [← e1]
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun y => w y - 1) (C := b) (.of_forall fun y => h y)
    simpa using this
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hm1
  have hlo : 1 - b ≤ m := by linarith [(abs_le.1 hm1).1]
  have hpos : 0 < m := by linarith
  have hb1 : 0 < 1 - b := by linarith
  refine ⟨hm1, ?_, fun y => ?_, ?_⟩
  · rw [integral_div, ← hm, div_self hpos.ne']
  · rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
    refine div_le_div₀ (by positivity) ?_ hb1 hlo
    have := abs_le.1 (h y); have := abs_le.1 hm1
    rw [abs_le]; constructor <;> linarith
  · have e2 : ∀ y, (w y / m - 1) ^ 2 = ((w y - 1) ^ 2 - 2 * (m - 1) * (w y - 1) + (m - 1) ^ 2) / m ^ 2 := fun y => by
      field_simp; ring
    simp_rw [e2]
    have i3 : Integrable (fun y => (w y - 1) ^ 2 - 2 * (m - 1) * (w y - 1)) Q := i2.sub (i1.const_mul _)
    rw [integral_div, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul, e1]
    have hsq : ∫ y, (w y - 1) ^ 2 ∂Q ≤ b ^ 2 := by
      have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun y => (w y - 1) ^ 2) (C := b ^ 2)
        (.of_forall fun y => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h y) 2)
      simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hb1.le hlo 2)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg (m - 1)]

theorem ratio : Ratio := by
  intro Y _ Q _ e η ε he hη hε h1 h2
  obtain ⟨y₀⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure Q
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (h1 y₀)
  have hw : ∀ y, |(1 + e y) * (1 + η y) - 1| ≤ 1.0002 * ε := fun y => by
    have a := h1 y; have b := h2 y
    have : (1 + e y) * (1 + η y) - 1 = e y + η y + e y * η y := by ring
    rw [this]
    have c : |e y * η y| ≤ ε * (ε / 10 ^ 4) := by
      rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) h0
    have d : ε * (ε / 10 ^ 4) ≤ ε / 10 ^ 4 := by nlinarith
    calc |e y + η y + e y * η y| ≤ |e y| + |η y| + |e y * η y| := abs_add_three _ _ _
      _ ≤ 1.0002 * ε := by linarith
  obtain ⟨-, k1, k2, k3⟩ := near_of_bound Q (w := fun y => (1 + e y) * (1 + η y)) (by fun_prop) (by linarith) hw
  have hb : 0 < 1 - 1.0002 * ε := by linarith
  refine ⟨k1, fun y => (k2 y).trans ?_, k3.trans ?_⟩
  · rw [div_le_iff₀ hb]; nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : 0.9997 ≤ (1 - 1.0002 * ε) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ε]

end Glaze.Proof
