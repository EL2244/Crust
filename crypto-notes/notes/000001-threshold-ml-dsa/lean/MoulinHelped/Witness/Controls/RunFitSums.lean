import MoulinHelped.Witness.Controls.RunFitUnsound
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem s3_not_dealer : s3 ∉ t3.dealers.toFinset := by rw [dealers3]; decide

theorem padded_s3 (o : PartyState G3) (fl n : ℕ) (x : ℕ → Moulin.Fp) : o.padded t3 s3 fl n x = 0 := by
  unfold PartyState.padded
  simp only [weightIn, if_neg s3_not_dealer, zero_smul, padOver, zero_add]
  funext k; simp [cut]
theorem pads_cancelT (T : Table G3) (s : Finset (Party G3)) (u : Use) :
    ∑ i ∈ s, padOver i s (heldT T i).streams u = 0 := by
  let g (i j : Party G3) : Vals := if i = j then 0 else if i < j then nth (((heldT T i).streams j).1 u)
    else -nth (((heldT T i).streams j).2 u)
  have anti : ∀ i ∈ s, ∀ j ∈ s, g j i = -g i j := by
    intro i _ j _
    by_cases e : i = j
    · subst e; simp [g]
    have A : ((heldT T j).streams i).1 = ((heldT T i).streams j).2 := rfl
    have B : ((heldT T j).streams i).2 = ((heldT T i).streams j).1 := rfl
    rcases lt_or_gt_of_ne e with l | l
    · simp [g, e, Ne.symm e, l, not_lt.2 l.le, B]
    · simp [g, e, Ne.symm e, l, not_lt.2 l.le, A]
  have split : ∑ i ∈ s, padOver i s (heldT T i).streams u = ∑ i ∈ s, ∑ j ∈ s, g i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [padOver, if_pos hi, ← Finset.sum_erase_add _ _ hi]
    simp only [g, if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]
  rw [split]
  refine Find.eq_zero_of_eq_neg_vals ?_
  calc ∑ i ∈ s, ∑ j ∈ s, g i j = ∑ i ∈ s, ∑ j ∈ s, g j i := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ j ∈ s, -g i j := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => anti i hi j hj
    _ = -∑ i ∈ s, ∑ j ∈ s, g i j := by simp only [Finset.sum_neg_distrib]
end MoulinHelped.Ablation.Game.Fit
