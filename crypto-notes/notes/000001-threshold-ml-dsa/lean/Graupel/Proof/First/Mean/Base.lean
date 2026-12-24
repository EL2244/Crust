import Common.Dist
import Common.Regularity.Proof.Ring
import Shared.Circuit.Base1Graupel
open Common
noncomputable section
namespace Moulin.Base
open Classical Finset Function
open scoped ENNReal
variable {α β γ : Type}

@[simp] theorem mean_pure'' (a : α) (g : α → ℝ≥0∞) : mean (PMF.pure a) g = g a := by
  unfold mean; rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]; simp
@[simp] theorem mean_pure''' (a : α) (g : α → ℝ≥0∞) : mean (pure a) g = g a := mean_pure'' a g
@[simp] theorem mean_bind'' (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    mean (p.bind f) g = mean p fun a => mean (f a) g := by
  unfold mean
  simp only [PMF.bind_apply, ENNReal.tsum_mul_right.symm, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
@[simp] theorem mean_bind''' (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    mean (p >>= f) g = mean p fun a => mean (f a) g := mean_bind'' p f g
@[simp] theorem mean_map'' (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  rw [PMF.map, mean_bind'']; simp
@[simp] theorem mean_const' (p : PMF α) (c : ℝ≥0∞) : mean p (fun _ => c) = c := by
  unfold mean; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem mean_mono' (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ g' a) : mean p g ≤ mean p g' := by
  unfold mean
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem mean_congr' (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a = g' a) : mean p g = mean p g' :=
  le_antisymm (mean_mono' p fun a ha => (h a ha).le) (mean_mono' p fun a ha => (h a ha).ge)
theorem mean_mul' (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) : mean p (fun a => c * g a) = c * mean p g := by
  unfold mean; rw [← ENNReal.tsum_mul_left]; congr 1; funext a; ring
theorem mean_point' (p : PMF α) (b : α) : mean p (fun a => if a = b then 1 else 0) = p b := by
  unfold mean; rw [tsum_eq_single b (fun a ha => by simp [ha])]; simp

end Moulin.Base
