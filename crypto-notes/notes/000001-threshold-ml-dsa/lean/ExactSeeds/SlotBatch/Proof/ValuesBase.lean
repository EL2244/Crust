import ExactSeeds.SlotBatch.Statement.Values
import ExactSeeds.Proof.BatchRounds
import ExactSeeds.Proof.RedrawLines
import ExactSeeds.Proof.BatchForms
/-! # Facts on batches that read no route, and drops by stock as a route -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.SlotBatch.Batch

export ExactSeeds.Proof.Batch (spread many mean_each_succ each_unif same_bind same_pure same_map same_each law_of_same
  lawWith_of_same several_each many_eq several_same lawWith_several masks_exists masks_same lawWith_masks draw_eq ideal_eq many_support
  mean_many_unif mean_each_merge mean_many_merge many_merge mean_uses pick_inj mean_many_sub mean_many_map plusBits here noncesOf
  slotsOf put held_ext true_go nonces_eq carried_nonces centred_eq mean_given_fibre maskLaw mean_draw_mask mean_ideal_mask
  rank_of_sort length_le width_eq tableB_eq tableA_one tableA_zero zero_of_ne named_range pick_some bits_le num_plus swap_pairs
  value_spot val_lt_q mean_kernel pick_iff pick_rank lifted IsGo Along settle_over host_over leaves_seq leaves_true leaves_any
  leaves_ite leaves_settle reqs map_set grown host_reqs)

theorem byStock_some {J C : Type} {order : List J} {want : J → C} {stock : ℕ → C} {n keep j l}
    (h : byStock order want stock n keep j = some l) : j ∈ order ∧ l < n ∧ keep l ∧ stock l = want j := by
  unfold byStock at h
  split_ifs at h with c
  exact ⟨c, pick_some h⟩
/-- Drops by stock as a route. -/
def stocks {J C : Type} (order : List J) (want : J → C) (stock : ℕ → C) : Route J where
  get := byStock order want stock
  kept _ _ _ _ h := ⟨(byStock_some h).2.1, (byStock_some h).2.2.1⟩
  once n keep j j' l h h' := by
    obtain ⟨a, -, -, e⟩ := byStock_some h
    obtain ⟨a', -, -, e'⟩ := byStock_some h'
    rw [byStock, if_pos a] at h
    rw [byStock, if_pos a', ← e', e] at h'
    exact (List.idxOf_inj (List.mem_filter.2 ⟨a, by simp⟩)).1 (pick_inj h h')
end ExactSeeds.SlotBatch.Proof.Batch

namespace ExactSeeds.SlotBatch.Proof
theorem routes : SlotBatch.Batch.Routes := fun _ _ order want stock => ⟨Batch.stocks order want stock, rfl⟩
end ExactSeeds.SlotBatch.Proof
