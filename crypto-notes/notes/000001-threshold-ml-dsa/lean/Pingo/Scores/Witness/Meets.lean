import Pingo.Scores.Main
import Pingo.Scores.Witness.Honest
import Pingo.Scores.Witness.Rotations
import Pingo.Statement.Stock

/-! # The premises of `Meets` and `FromRotations` hold together -/
noncomputable section
namespace Pingo.Scores.Witness
open Finset Classical Common JointTest Pingo.Coin

/-- At some row (the proof takes the first, with the key zero), with `f` corrupt parties, exact draws and strings that are never void, some deal and key are good, and
the game on attempts has its premises at `Z` and the tail of the row. The handed values here show the whole deal. -/
theorem meets_met : ∃ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active), Γ.row ∈ rows ∧
    Γ.draws = exact Γ.row Γ.tw ∧ #C = Γ.row.f ∧ (∀ w, ¬ Γ.tw.void w) ∧ (∃ d k, Good Γ C h d k) ∧
    (test Γ C h some).Meets (Good Γ C h)
      (figures Γ.row (rowZ Γ.row + 2⁻¹ ^ 118) 26900 (rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ))) := by
  obtain ⟨tw, live, -, R⟩ := rotations_met
  obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
  let Γ : Family := ⟨row, counting 5 (by norm_num [prime]), tw, exact row tw, Unit, pure (0, (), fun _ _ => part), .spec 3 20250⟩
  let C : Finset (Party Γ) := ({0, 1} : Finset (Fin 5))
  let h : Handed Γ := ⟨Dealt Γ, id, (·.1), (·.2), fun d T => ∑ i ∈ T.1 \ C, (d.2 i T.1).pair - JointTest.real 0,
    fun d T => ∑ i ∈ T.1 \ C, (d.2 i T.1).share - modq (0 : Pair).1⟩
  have c : #C = Γ.row.f := card_pair (show (0 : Fin 5) ≠ 1 by decide)
  obtain ⟨l, t⟩ := fromRotations Γ C part_passes.1 c.le R
  refine ⟨Γ, C, h, show 0 < 3 by norm_num, part_passes.1, rfl, c, live, ⟨((), fun _ _ => part), ((0, A), 0),
    ⟨rfl, fun _ _ => rfl, fun _ => (add_sub_cancel _ _).symm, fun _ => (add_sub_cancel _ _).symm, fun _ _ _ => part_passes.2.2⟩, hA⟩,
    meets Γ C h _ _ _ _ part_passes.1 rfl c.le ?_ (by norm_num) (by norm_num) ?_ l t⟩
  · rw [rowZ, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · rw [rowTail]; positivity

end Pingo.Scores.Witness
