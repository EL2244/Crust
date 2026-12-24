import CoordinatorBinary.Kit
import CoordinatorBinary.BatchCoord.SrcOk
import CoordinatorBinary.BatchCoord.Binaries
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64Ok
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64Ok
/-! The coordinator of a batch on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor JCode

theorem batchEntry_mem (e : BatchEntry) : batchEntry e ∈ Small.srcBatchCoord.E.map (·.2) := Small.BatchCoordSrc.entries ▸ List.mem_map_of_mem (by cases e <;> simp [batchEntries])
/-- **Both binaries carry out the program and keep the store.** -/
theorem batchCoord_carried (i : Bool) : Carries (batchCoords batchEntry i) batchEntry := by
  cases i
  · exact carries_of Small.BatchCoordSrc.ok batchEntry_mem BatchCoordX64.ok BatchCoordX64.kept BatchCoordX64.ending BatchCoordX64.places BatchCoordX64.small
      (by decide +kernel) Small.X64.full (.inl ⟨Small.X64.fast_eq, rfl⟩)
  · exact carries_of Small.BatchCoordSrc.ok batchEntry_mem BatchCoordA64.ok BatchCoordA64.kept BatchCoordA64.ending BatchCoordA64.places BatchCoordA64.small
      (by decide +kernel) Small.A64.view (.inr ⟨Small.A64.fast_eq, rfl⟩)
end Threshold.Moulin.On
