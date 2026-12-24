import Sylvanite.Spec.Oracle
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
# Probability preservation

Hoelder's inequality in the form used for Renyi arguments of integer order `a`.
-/

namespace Sylvanite.Math.Renyi

open ENNReal

/-- A bound `p ^ a ≤ M * q ^ (a - 1)` that holds term by term holds for the sums. -/
theorem tsum_pow_le {α : Type*} {a : ℕ} (ha : 1 ≤ a) {p M q : α → ℝ≥0∞}
    (h : ∀ x, p x ^ a ≤ M x * q x ^ (a - 1)) :
    (∑' x, p x) ^ a ≤ (∑' x, M x) * (∑' x, q x) ^ (a - 1) := by
  rcases ha.eq_or_lt with rfl | ha1
  · simpa using ENNReal.tsum_le_tsum fun x => by simpa using h x
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set A : ℝ := b + 1 with hA
  have hA0 : 0 < A := by positivity
  have hconj : A.HolderConjugate (A / b) := by
    have := Real.HolderConjugate.conjExponent (p := A) (by linarith)
    simpa [Real.conjExponent, hA] using this
  have hcast : ((b + 1 : ℕ) : ℝ) = A := by simp [hA]
  have hpt : ∀ x, p x ≤ M x ^ (1 / A) * q x ^ ((b : ℝ) / A) := fun x => by
    have := ENNReal.rpow_le_rpow (h x) (z := 1 / A) (by positivity)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hcast, mul_one_div_cancel hA0.ne',
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, mul_one_div] at this
  let _ : MeasurableSpace α := ⊤
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (MeasureTheory.Measure.count (α := α)) hconj
    (f := fun x => M x ^ (1 / A)) (g := fun x => q x ^ ((b : ℝ) / A))
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  simp only [MeasureTheory.lintegral_count, Pi.mul_apply, ← ENNReal.rpow_mul] at hH
  have e1 : 1 / A * A = 1 := by field_simp
  have e2 : (b : ℝ) / A * (A / b) = 1 := by field_simp
  simp only [e1, e2, ENNReal.rpow_one] at hH
  have h2 := ENNReal.rpow_le_rpow ((ENNReal.tsum_le_tsum hpt).trans hH) hA0.le
  have e3 : 1 / (A / b) * A = b := by field_simp
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hA0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e1, e3,
    ENNReal.rpow_one, ← hcast, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at h2

/-- The same for expectations. -/
theorem Ex_pow_le {α} (μ : PMF α) {a : ℕ} (ha : 1 ≤ a) {p M q : α → ℝ≥0∞}
    (h : ∀ x, p x ^ a ≤ M x * q x ^ (a - 1)) :
    Ex μ p ^ a ≤ Ex μ M * Ex μ q ^ (a - 1) := by
  refine tsum_pow_le ha fun x => ?_
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have := h x
  simp only [Nat.add_sub_cancel] at this ⊢
  calc (μ x * p x) ^ (b + 1) = μ x ^ (b + 1) * p x ^ (b + 1) := mul_pow _ _ _
    _ ≤ μ x ^ (b + 1) * (M x * q x ^ b) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem Ex_const {α} (μ : PMF α) (c : ℝ≥0∞) : Ex μ (fun _ => c) = c := by
  simp [Ex, ENNReal.tsum_mul_right]

theorem Ex_mono {α} (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : Ex μ f ≤ Ex μ g :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

end Sylvanite.Math.Renyi
