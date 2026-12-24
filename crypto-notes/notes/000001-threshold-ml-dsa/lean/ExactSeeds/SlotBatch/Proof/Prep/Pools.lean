import ExactSeeds.SlotBatch.Statement.Pools
import ExactSeeds.SlotBatch.Proof.Prep.Stocked
import ExactSeeds.Proof.RoundsPools
/-! # Output at the pools of the specification, with drops by slot -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Batch Design
open Common hiding shown law
open ExactSeeds.Proof.Batch (pool_nonces pool_digits long_covers short_covers)
open scoped ENNReal

theorem stockedAtPools : StockedAtPools := fun N D Λ r S S' drops names nonces digits => by
  refine (stocked_of drops names (ε := fun s => if s ∈ S then 1 / 30 else 0) (ε' := fun z => if z ∈ S' then 1 / 1024 else 0)
    (fun s => ?_) fun z => ?_).trans_eq ?_
  · obtain ⟨a, b, c, d⟩ := nonces s
    rw [← listed_eq] at a b c d
    rw [← lined_eq] at d
    split_ifs with h
    · exact pool_nonces le_rfl (by norm_num) (long_covers b c d)
    · simp [a h]
  · obtain ⟨a, c, d⟩ := digits z.1 z.2
    rw [← listed_eq] at a c d
    rw [← among_sum] at d
    split_ifs with h
    · exact pool_digits (short_covers c d)
    · simp [a h]
  · simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
end ExactSeeds.SlotBatch.Prep.Proof
