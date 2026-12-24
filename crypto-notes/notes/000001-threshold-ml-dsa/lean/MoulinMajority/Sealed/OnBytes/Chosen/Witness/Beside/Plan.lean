import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresRun
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.BesideStatement
import MoulinMajority.Witness.Runs.Find2Calm
import MoulinMajority.Witness.Runs.RestQuadTable
/-! # The run beside a corrupt member: Plan -/
namespace MoulinMajority.Beside.ByteMove.Run
end MoulinMajority.Beside.ByteMove.Run
namespace MoulinMajority.Beside.ByteMove.Run.Script
end MoulinMajority.Beside.ByteMove.Run.Script
namespace MoulinMajority.Beside.ByteMove.Run.Walk
end MoulinMajority.Beside.ByteMove.Run.Walk
namespace MoulinMajority.Witness.Beside
end MoulinMajority.Witness.Beside
noncomputable section
namespace MoulinMajority.Witness.Beside
open MoulinMajority.Witness hiding KeyEarly KeyLate keepK keyR key_early_of' key_late_of key_late_of' make_early make_ok make_values mk0 mk0_ok trio trio_ok trio_on_zero
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
/-- Committees of three, where machine 2 is corrupt. -/
def trio (m : ℕ) : Setup := ⟨3 * m, 64, 1, 1, 1, 32, univ.filter (·.val = 2), fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32⟩
theorem trio_ok (m : ℕ) : (trio m).Ok := by
  refine ⟨fun j => ⟨by simp [trio], by simp only [trio]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    have ha' : a.val / 3 = ρ := (mem_filter.1 ha).2
    have hb' : b.val / 3 = ρ := (mem_filter.1 hb).2
    have : a.val < b.val := hab
    show a.val % 3 + 1 < b.val % 3 + 1
    omega
  · have one : #(trio m).corrupt ≤ 1 := card_le_one.2 fun a u b v => by
      have e (x : Fin (3 * m)) (h : x ∈ univ.filter fun j : Fin (3 * m) => j.val = 2) : x.val = 2 := by simpa using h
      exact Fin.ext ((e a u).trans (e b v).symm)
    exact (card_le_card inter_subset_right).trans (one.trans (show 1 ≤ (3 - 1) / 2 by norm_num))
  · by_cases h : (trio m).members ρ = ∅
    · exact .inl h
    · right
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 h
      have hj' : j.val / 3 = ρ := (mem_filter.1 hj).2
      have hlt : 3 * ρ + 2 < 3 * m := by have := j.2; simp only [trio] at this; omega
      let x (i : ℕ) (hi : i < 3) : Party (trio m) := ⟨3 * ρ + i, by simp only [trio]; omega⟩
      have hsub : ({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) ⊆ (trio m).members ρ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        apply mem_filter.2; refine ⟨mem_univ _, ?_⟩
        show y.val / 3 = ρ
        rcases hy with rfl | rfl | rfl <;> simp only [x] <;> omega
      have hc : #({x 0 (by norm_num), x 1 (by norm_num), x 2 (by norm_num)} : Finset _) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [x, Fin.ext_iff]
      refine ⟨le_rfl, ?_, by simp [trio, Up.most]⟩
      show 3 ≤ #((trio m).members ρ)
      exact hc.symm.le.trans (card_le_card hsub)
end MoulinMajority.Witness.Beside
