import Graupel.Proof.Gauss.Core.Dom
import Graupel.Proof.Gauss.Text.Facts
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Hops.Core
open Classical Function Graupel.Proof.Games Common
open scoped ENNReal
variable {α β : Type}

theorem avg_comm (p : PMF α) (p' : PMF β) (φ : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' (φ a)) = avg p' fun b => avg p (φ · b) := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm (p _)]; exact ENNReal.tsum_comm
section
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem avg_equiv (e : α ≃ β) (φ : β → ℝ≥0∞) : avg (unif α) (fun a => φ (e a)) = avg (unif β) φ := by
  rw [← avg_map, unif_map_equiv]
theorem avg_prod (φ : α × β → ℝ≥0∞) : avg (unif (α × β)) φ = avg (unif α) fun a => avg (unif β) fun b => φ (a, b) := by
  simp only [avg, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_prod', ENNReal.mul_inv (.inr (by simp)) (.inl (by simp))]
theorem avg_update {n : ℕ} (J : Fin n) (φ : (Fin n → α) → ℝ≥0∞) :
    avg (unif α) (fun x => avg (unif (Fin n → α)) fun o => φ (update o J x)) = avg (unif (Fin n → α)) φ := by
  let e : α × (Fin n → α) ≃ α × (Fin n → α) := Involutive.toPerm (fun p => (p.2 J, update p.2 J p.1)) fun p => by simp
  have := avg_equiv e fun p => φ p.2
  rw [avg_prod, avg_prod] at this
  exact this.trans (avg_const (unif α) (avg (unif (Fin n → α)) φ))
end

end Graupel.Proof.Hops.Core
