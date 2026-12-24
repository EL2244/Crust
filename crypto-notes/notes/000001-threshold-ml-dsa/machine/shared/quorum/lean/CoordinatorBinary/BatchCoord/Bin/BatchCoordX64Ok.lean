import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A1
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A2
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A3
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A4
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A5
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A6
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A7
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A8
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A9
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A10
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A11
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A12
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A13
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A14
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A15
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A16
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A17
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A18
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A19
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A20
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A21
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A22
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A23
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A24
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A25
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A26
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A27
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A28
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A29
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A30
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64A31
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64B
import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64C
/-! The image passes all checks. -/
namespace Threshold.Processor.BatchCoordX64
open Small
open Lang

theorem rest : data.restOk srcBatchCoord [keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10, keys11, keys12, keys13, keys14, keys15, keys16, keys17, keys18, keys19, keys20, keys21, keys22, keys23, keys24, keys25, keys26, keys27, keys28, keys29, keys30, keys31].flatten = true := by decide +kernel
theorem ok : data.Ok data.wide srcBatchCoord :=
  data.ok_with data.wide srcBatchCoord (.inl X64.fast_eq) [keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10, keys11, keys12, keys13, keys14, keys15, keys16, keys17, keys18, keys19, keys20, keys21, keys22, keys23, keys24, keys25, keys26, keys27, keys28, keys29, keys30, keys31]
    (by simp only [List.forall_mem_cons, fns1, fns2, fns3, fns4, fns5, fns6, fns7, fns8, fns9, fns10, fns11, fns12, fns13, fns14, fns15, fns16, fns17, fns18, fns19, fns20, fns21, fns22, fns23, fns24, fns25, fns26, fns27, fns28, fns29, fns30, fns31]; simp) hfns rest hashers tabs entryInfos

end Threshold.Processor.BatchCoordX64
