import ExactSeeds.SlotBatch.Statement.Matching
import ExactSeeds.SlotBatch.Proof.Prep.Rules
/-! # The written matching is that of the proof of the rules -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Design

theorem part_eq {N : ℕ} {D : Design N} {α : Type} [AddCommMonoid α] (t : D.setting.Sets → Option D.setting.Stream) (j : D.base.H)
    (g : D.setting.Stream → α) : part t (some j) g = Rules.pieces (Rules.hide j t) g := by
  unfold part Rules.pieces Rules.hide
  rw [sum_filter]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : j ∈ U.1 <;> simp [h]
theorem matched : Matched := fun N D hD X y hX hs => by
  have e : Design.gap y = Rules.gap y := by
    funext t v e s ⟨_, c, h⟩
    subst h
    cases c with
    | inl c => simp only [Design.gap, Rules.gap, named, part_eq, if_true, Rules.entered, add_comm (e _)]
    | inr l => simp only [Design.gap, Rules.gap, part_eq, Rules.summand]
  rw [Order.matching, e]
  exact Rules.good y hD hX hs
end ExactSeeds.SlotBatch.Prep.Proof
