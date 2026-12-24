import ExactSeeds.SlotBatch.Proof.ValuesBase
/-! # The gate of a batch is its hidden summand plus known numbers in range -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset Common ExactSeeds.SlotBatch.Batch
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

end ExactSeeds.SlotBatch.Proof.Batch
