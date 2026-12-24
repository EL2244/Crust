import Rejected.Basic
/-! An additive map onto a finite group takes the uniform law to the uniform law. -/
open Finset
namespace MlDsa.Complete
open Rejected (avg)

theorem avg_onto {M V : Type} [AddCommGroup M] [AddCommGroup V] [Fintype M] [Fintype V] (L : M → V)
    (add : ∀ a b, L (a + b) = L a + L b) (onto : ∀ v, ∃ b, L b = v) (w : V) (G : V → ℝ) :
    avg univ (fun a => G (L a + w)) = avg univ G := by
  have s : ∀ v, ∑ a, G (L a + w) = ∑ a, G (v + (L a + w)) := fun v => by
    obtain ⟨b, rfl⟩ := onto v
    rw [← Equiv.sum_comp (Equiv.addRight b) fun a => G (L a + w)]
    exact sum_congr rfl fun a _ => by
      show G (L (a + b) + w) = _
      rw [add, add_comm (L a), add_assoc]
  have e : ∑ _v : V, ∑ a, G (L a + w) = ∑ _a : M, ∑ v, G v := by
    rw [sum_congr rfl fun v _ => s v, sum_comm]
    exact sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addRight (L a + w)) G
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at e
  have m : ((univ : Finset M).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨0, mem_univ _⟩).ne'
  have v : ((univ : Finset V).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨0, mem_univ _⟩).ne'
  unfold avg
  rw [div_eq_div_iff m v, mul_comm, e, mul_comm]
end MlDsa.Complete
