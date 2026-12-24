import Common.Dist
/-! # Means over distributions, and uniform distributions under additive maps -/
noncomputable section
namespace Moulin.Proof
open Classical Common Finset Function
open scoped ENNReal
variable {α β : Type}

theorem mean_pure (a : α) (g : α → ℝ≥0∞) : mean (PMF.pure a) g = g a := by
  simp [mean, PMF.pure_apply]
theorem mean_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) : mean (p.bind f) g = mean p fun a => mean (f a) g := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem mean_map (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  rw [← PMF.bind_pure_comp, mean_bind]; simp only [comp_apply, mean_pure]
theorem mean_const (p : PMF α) (c : ℝ≥0∞) : mean p (fun _ => c) = c := by
  rw [mean, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem mean_comm (p : PMF α) (p' : PMF β) (g : α → β → ℝ≥0∞) :
    mean p (fun a => mean p' (g a)) = mean p' fun b => mean p fun a => g a b := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
theorem mean_mono (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a, g a ≤ g' a) : mean p g ≤ mean p g' :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _
theorem mean_add (p : PMF α) (g g' : α → ℝ≥0∞) : mean p (fun a => g a + g' a) = mean p g + mean p g' := by
  simp only [mean, mul_add, ENNReal.tsum_add]
theorem mean_le_one (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a ≤ 1) : mean p g ≤ 1 :=
  (mean_mono p h).trans (mean_const p 1).le
theorem mean_point (p : PMF α) (a : α) : mean p (fun x => if x = a then 1 else 0) = p a := by
  simp [mean]
theorem bind_apply_eq (p : PMF α) (f : α → PMF β) (b : β) : p.bind f b = mean p fun a => f a b := PMF.bind_apply _ _ _

section Finite
variable [Fintype α] [Fintype β]
theorem mean_unif [Nonempty α] (g : α → ℝ≥0∞) : mean (unif α) g = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * g a := by
  simp only [mean, PMF.uniformOfFintype_apply, tsum_fintype]
/-- A bijection keeps the uniform distribution. -/
theorem mean_unif_equiv [Nonempty α] (e : α ≃ α) (g : α → ℝ≥0∞) : mean (unif α) (fun a => g (e a)) = mean (unif α) g := by
  simp only [mean_unif]; exact Equiv.sum_comp e fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * g a
theorem mean_unif_prod [Nonempty α] [Nonempty β] (g : α × β → ℝ≥0∞) :
    mean (unif (α × β)) g = mean (unif α) fun a => mean (unif β) fun b => g (a, b) := by
  simp only [mean_unif, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]
/-- An additive map onto a finite group carries the uniform distribution to the uniform distribution. -/
theorem mean_unif_onto [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f) (g : β → ℝ≥0∞) :
    mean (unif α) (fun a => g (f a)) = mean (unif β) g := by
  have h (b : β) : mean (unif α) (fun a => g (f a)) = mean (unif α) fun a => g (f a + b) := by
    obtain ⟨c, rfl⟩ := hf b
    simp only [← map_add]
    exact (mean_unif_equiv (Equiv.addRight c) fun a => g (f a)).symm
  calc mean (unif α) (fun a => g (f a)) = mean (unif β) fun b => mean (unif α) fun a => g (f a + b) := by
        rw [← mean_const (unif β) (mean _ _)]; exact congrArg _ (funext h)
    _ = mean (unif α) fun a => mean (unif β) fun b => g (f a + b) := mean_comm _ _ _
    _ = mean (unif α) fun _ => mean (unif β) g :=
        congrArg _ (funext fun a => mean_unif_equiv (Equiv.addLeft (f a)) g)
    _ = _ := mean_const _ _
theorem map_unif_onto [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f) : (unif α).map f = unif β := by
  ext b; rw [← mean_point, mean_map, mean_unif_onto f hf fun x => if x = b then 1 else 0, mean_point]
end Finite
end Moulin.Proof
