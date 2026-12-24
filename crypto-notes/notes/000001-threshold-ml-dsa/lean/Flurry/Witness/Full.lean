import Flurry.Witness.FullRun
import Flurry.Witness.FullRows
/-! # The honest run of the full game: the theorems -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong

theorem rowsSign : RowsSign := rowsSign_of reaches
theorem meets : Meets := by
  have c86 : #({i | i.val < 86} : Finset (Fin 128)) = 86 := by decide +kernel
  have fill {large N T U} {C D S R : Finset (Fin N)} (a : T ≤ #S ∧ S ⊆ D ∧ R ⊆ S ∧ #D ≤ U ∧ ∀ j ∈ D, ∀ i ≤ j, i ∉ C)
      (b : charge (640 * 2 ^ 32) (#S - T + 1) ≤ initial T (Rows.row large #D).B #D) : Fill large N T U C D S R :=
    ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, b⟩
  refine ⟨fun large => ⟨fill (by decide) ?_, fill (by decide) (by cases large <;> decide +kernel)⟩,
    ⟨c86.ge, subset_univ _, fun i hi => ?_, by simp [Rows.setting], fun _ _ _ _ => notMem_empty _,
      room true 128 86 128 ∅ _ le_rfl c86.ge (.inr ⟨rfl, by simp [Rows.setting]⟩)⟩,
    ⟨c86.ge, subset_rfl, empty_subset _, c86.le, fun j hj i l hi => ?_, room false 128 86 86 _ _ le_rfl c86.ge (.inl rfl)⟩⟩
  · cases large <;> decide +kernel
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans (by decide)⟩
  · exact ((mem_filter.1 hi).2.trans (Fin.le_def.1 l)).not_gt (mem_filter.1 hj).2
/-- The run is played in the game of the bound, within its counts, and each session that passes can occur. -/
theorem honestRun : Same ∧ Counts ∧ Reaches := ⟨same, counts, reaches⟩
/-- On the rows such sessions exist. -/
theorem signsOnRows : RowsSign ∧ Draw ∧ Room ∧ Meets := ⟨rowsSign, draw, room, meets⟩
end Flurry.Wit.Full
