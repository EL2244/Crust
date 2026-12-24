import ExactSeeds.Statement.Batch
/-! # The gate of a batch is its hidden summand plus known numbers in range -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Common ExactSeeds.Batch
open scoped BigOperators

variable {N : ℕ} {G : Program N}

theorem gate_eq (x : Run G) {g : ℕ} (h : g < x.r.gates) (k : Fin (6 * 256)) :
    x.gate g k = ((x.ξ.hidden g k).val + x.known.named g k : ℤ) := by
  have e : ∑ o, ((x.summand g k o).val : Fq) =
      (x.ξ.hidden g k).val + ∑ d ∈ univ.erase (x.known.lacks g k), ((x.known.summand g k d).val : Fq) := by
    rw [← add_sum_erase univ _ (mem_univ (x.known.lacks g k)), Run.summand, Function.update_self]
    exact congrArg _ (sum_congr rfl fun d hd => by rw [Function.update_of_ne (ne_of_mem_erase hd)])
  rw [Fintype.sum_option] at e
  rw [Run.gate, Run.sum, if_pos h, Known.named]
  push_cast
  rw [← e]
  ring

theorem named_range {f : ℕ} (K : Known f) (g : ℕ) (k : Fin (6 * 256)) : 0 ≤ K.named g k ∧ K.named g k ≤ f * 1023 := by
  refine ⟨sum_nonneg fun _ _ => Int.natCast_nonneg _, ?_⟩
  have := sum_le_card_nsmul (univ.erase (K.lacks g k)) (fun d => ((K.summand g k d).val : ℤ)) 1023 fun d _ => by
    have := (K.summand g k d).2
    omega
  rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel,
    nsmul_eq_mul] at this
end ExactSeeds.Proof.Batch
