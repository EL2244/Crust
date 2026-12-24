import Common.Laws
import Moulin.Statement.Field
noncomputable section
namespace Moulin.Proof.Up.Alg
open Classical Finset Function Common
open scoped ENNReal
variable {α β : Type}

theorem avg_unif_eq [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) :
    avg (unif α) g = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * g a := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype]
theorem avg_unif_onto [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f)
    (g : β → ℝ≥0∞) : avg (unif α) (fun a => g (f a)) = avg (unif β) g := by
  have h (b : β) : avg (unif α) (fun a => g (f a)) = avg (unif α) fun a => g (f a + b) := by
    obtain ⟨c, rfl⟩ := hf b
    simp only [avg_unif_eq, ← map_add]
    exact (Equiv.sum_comp (Equiv.addRight c) fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * g (f a)).symm
  have one (γ : Type) [Fintype γ] [Nonempty γ] (x : ℝ≥0∞) : ∑ _ : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ * x = x := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [← one β (avg _ fun a => g (f a)), sum_congr rfl fun b _ => congrArg _ (h b), ← one α (avg (unif β) g)]
  simp only [avg_unif_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft (f a)) fun b => (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * g b)]
  exact sum_congr rfl fun b _ => mul_left_comm _ _ _

end Moulin.Proof.Up.Alg
