import CoordinatorBinary.Kit
import CoordinatorBinary.SrcOk
import CoordinatorBinary.Binaries
import CoordinatorBinary.Bin.PhaseCoordX64Ok
import CoordinatorBinary.Bin.PhaseCoordA64Ok
/-! Phase and dispute of the coordinator on machine code. -/
namespace Threshold.Moulin.On
open Lang Processor JCode

theorem phaseEntry_mem (e : PhaseEntry) : phaseEntry e ∈ Small.srcPhaseCoord.E.map (·.2) := Small.PhaseCoordSrc.entries ▸ List.mem_map_of_mem (by cases e <;> simp [phaseEntries])
/-- **Both binaries carry out the program and keep the store.** -/
theorem coordinator_carried (i : Bool) : Carries (phaseCoord phaseEntry i) phaseEntry := by
  cases i
  · exact carries_of Small.PhaseCoordSrc.ok phaseEntry_mem PhaseCoordX64.ok PhaseCoordX64.kept PhaseCoordX64.ending PhaseCoordX64.places PhaseCoordX64.small
      (by decide +kernel) Small.X64.full (.inl ⟨Small.X64.fast_eq, rfl⟩)
  · exact carries_of Small.PhaseCoordSrc.ok phaseEntry_mem PhaseCoordA64.ok PhaseCoordA64.kept PhaseCoordA64.ending PhaseCoordA64.places PhaseCoordA64.small
      (by decide +kernel) Small.A64.view (.inr ⟨Small.A64.fast_eq, rfl⟩)
end Threshold.Moulin.On
