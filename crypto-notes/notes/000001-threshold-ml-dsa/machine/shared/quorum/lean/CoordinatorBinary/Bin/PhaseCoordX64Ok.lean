import CoordinatorBinary.Bin.PhaseCoordX64A1
import CoordinatorBinary.Bin.PhaseCoordX64A2
import CoordinatorBinary.Bin.PhaseCoordX64A3
import CoordinatorBinary.Bin.PhaseCoordX64A4
import CoordinatorBinary.Bin.PhaseCoordX64A5
import CoordinatorBinary.Bin.PhaseCoordX64A6
import CoordinatorBinary.Bin.PhaseCoordX64A7
import CoordinatorBinary.Bin.PhaseCoordX64A8
import CoordinatorBinary.Bin.PhaseCoordX64A9
import CoordinatorBinary.Bin.PhaseCoordX64A10
import CoordinatorBinary.Bin.PhaseCoordX64B
import CoordinatorBinary.Bin.PhaseCoordX64C
/-! The image passes all checks. -/
namespace Threshold.Processor.PhaseCoordX64
open Small
open Lang

theorem rest : data.restOk srcPhaseCoord [keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10].flatten = true := by decide +kernel
theorem ok : data.Ok data.wide srcPhaseCoord :=
  data.ok_with data.wide srcPhaseCoord (.inl X64.fast_eq) [keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10]
    (by simp only [List.forall_mem_cons, fns1, fns2, fns3, fns4, fns5, fns6, fns7, fns8, fns9, fns10]; simp) hfns rest hashers tabs entryInfos

end Threshold.Processor.PhaseCoordX64
