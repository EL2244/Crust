import Ogive.Proof.Rows.CellsFirst
import Ogive.Proof.Rows.CellsSecond
import Ogive.Proof.Rows.CellsThird
/-! # The masses of one count lie in the intervals of the tables -/
namespace Ogive.Ints
open Ogive.Ints.Normal

theorem mem_thirds {α : Type} {l : List α} {x : α} (a : ℕ) (h : x ∈ l.drop a) : x ∈ (l.drop a).take 3 ∨ x ∈ l.drop (a + 3) := by
  rwa [← List.take_append_drop 3 (l.drop a), List.mem_append, List.drop_drop] at h
theorem toTabled : ToTabled := fun c o x m => by
  have use {a : ℕ} (h : checks a 3 = true) (m : x ∈ (lines.drop a).take 3) : Tabled x.1.ρ x.2 :=
    tabled_of_check c o _ _ (List.all_eq_true.1 h x m)
  refine (mem_thirds 0 m).elim (use checks_0) fun m => (mem_thirds 3 m).elim (use checks_3) fun m => (mem_thirds 6 m).elim (use checks_6) fun m =>
    (mem_thirds 9 m).elim (use checks_9) fun m => (mem_thirds 12 m).elim (use checks_12) fun m => (mem_thirds 15 m).elim (use checks_15) fun m => ?_
  exact absurd m List.not_mem_nil
/-- An entry that is moved by two units fails the check. -/
example : check 3 781 1303 ⟨-12, 0, (3041477139, 270) :: (tables.headD ⟨0, 0, []⟩).masses.tail⟩ = true ∧
    check 3 781 1303 ⟨-12, 0, (3041477141, 270) :: (tables.headD ⟨0, 0, []⟩).masses.tail⟩ = false := by decide +kernel
end Ogive.Ints
