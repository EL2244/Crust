import Mathlib
/-! Truncation (Lemma 2). -/
open MeasureTheory
namespace Race
/-- X is the further time of the algorithm and Win the event that it solves the problem. Halted when the further
time reaches x, the algorithm has strict time T + x, so the work factor W gives the hypothesis hcut. -/
theorem truncation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (h0 : ∀ ω, 0 ≤ X ω) (hX : Integrable X μ) (Win : Set Ω) (T t W : ℝ) (ht : 0 < t) (hW : 0 < W)
    (hE : ∫ ω, X ω ∂μ ≤ t) (hcut : ∀ x, 0 < x → μ.real (Win ∩ {ω | X ω < x}) ≤ (T + x) / W) :
    μ.real Win ≤ T / W + 2 * √(t / W) := by
  have hx : 0 < √(t * W) := Real.sqrt_pos.2 (mul_pos ht hW)
  have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hX √(t * W)
  have h2 : μ.real {ω | √(t * W) ≤ X ω} ≤ t / √(t * W) := by
    rw [le_div_iff₀ hx]; linarith
  have h3 : μ.real Win ≤ μ.real (Win ∩ {ω | X ω < √(t * W)}) + μ.real {ω | √(t * W) ≤ X ω} := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    exact (lt_or_ge (X ω) _).imp (fun h => ⟨hω, h⟩) id
  refine h3.trans ((add_le_add (hcut _ hx) h2).trans (le_of_eq ?_))
  have a : 0 < √t := Real.sqrt_pos.2 ht
  have b : 0 < √W := Real.sqrt_pos.2 hW
  rw [Real.sqrt_mul ht.le, Real.sqrt_div ht.le]
  obtain ⟨x, hx', rfl⟩ : ∃ x, 0 < x ∧ t = x*x := ⟨√t, a, (Real.mul_self_sqrt ht.le).symm⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ W = y*y := ⟨√W, b, (Real.mul_self_sqrt hW.le).symm⟩
  rw [Real.sqrt_mul_self hx'.le, Real.sqrt_mul_self hy.le]; field_simp; ring
end Race
#print axioms Race.truncation
