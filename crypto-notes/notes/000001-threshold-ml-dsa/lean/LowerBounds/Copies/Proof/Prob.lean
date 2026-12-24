import Common.Dist
/-! # Small facts on means and chances -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common
open scoped ENNReal
variable {α β : Type}

theorem mean_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    mean (p.bind f) g = mean p fun a => mean (f a) g := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem mean_pure (a : α) (g : α → ℝ≥0∞) : mean (PMF.pure a) g = g a := by
  rw [mean, tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem mean_map (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  rw [← PMF.bind_pure_comp, mean_bind]; simp only [Function.comp, mean_pure]

theorem mean_mono {p : PMF α} {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ g' a) : mean p g ≤ mean p g' := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) _
  · simp [(p.apply_eq_zero_iff a).2 ha]

theorem mean_add (p : PMF α) (g g' : α → ℝ≥0∞) : mean p (fun a => g a + g' a) = mean p g + mean p g' := by
  simp only [mean, mul_add, ENNReal.tsum_add]

theorem mean_const (p : PMF α) (c : ℝ≥0∞) : mean p (fun _ => c) = c := by
  simp only [mean, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem mean_mul (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) : mean p (fun a => c * g a) = c * mean p g := by
  simp only [mean, ← ENNReal.tsum_mul_left, mul_left_comm]

theorem mean_sum {ι : Type} (s : Finset ι) (p : PMF α) (g : ι → α → ℝ≥0∞) :
    mean p (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, mean p (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | insert i s hi ih => simp only [Finset.sum_insert hi, mean_add, ih]

/-- The indicator of an event. -/
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; split_ifs with hp hq <;> simp_all

theorem prob_eq (p : PMF α) (s : Set α) : p.toOuterMeasure s = mean p fun a => ind (a ∈ s) := by
  rw [PMF.toOuterMeasure_apply, mean]
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ s <;> simp [ind, h]

theorem prob_bind (p : PMF α) (f : α → PMF β) (s : Set β) :
    (p.bind f).toOuterMeasure s = mean p fun a => (f a).toOuterMeasure s := PMF.toOuterMeasure_bind_apply _ _ _

theorem prob_compl (p : PMF α) (s : Set α) : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [prob_eq, prob_eq, ← mean_add, ← mean_const p 1]
  congr 1; funext a; by_cases h : a ∈ s <;> simp [ind, h]
end LowerBounds.Copies
