import RobustTables.Statement.Progress

/-! # Batches go on after an event -/
noncomputable section
namespace RobustTables
open Finset

/-- While only cheaters are named or late, at least `2f + 1` of the `3f + 1` holders are active. They have endless names for batches, so one name is new. -/
theorem batchesGoOn : BatchesGoOn := by
  intro p X C ε Q β B P ok hC sub endless cap
  have many : p.T ≤ #B.active := by
    have out := (card_le_card sub).trans hC
    have all : #(univ : Finset p.Party) = p.N := by simp
    have n := ok.holders.1
    have t := ok.holders.2.1
    rw [Firm.Books.active, card_sdiff_of_subset (subset_univ _), all]
    omega
  obtain ⟨b, ⟨crew, short, good⟩, new⟩ := (endless _ many).exists_notMem_finite (B.batches.map (·.1)).finite_toSet
  exact ⟨b, good, crew, fun size h => ⟨new, crew.le, h, by omega⟩⟩

end RobustTables
