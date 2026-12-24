import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A1
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A2
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A3
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A4
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A5
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A6
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A7
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A8
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A9
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A10
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A11
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A12
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A13
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A14
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A15
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A16
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A17
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A18
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A19
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A20
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A21
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A22
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A23
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A24
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A25
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A26
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64A27
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64B
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64C
/-! The image passes all checks. -/
namespace Threshold.Processor.BatchCoordA64
open Small
open Lang

theorem rest : data.restOk srcBatchCoord [keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10, keys11, keys12, keys13, keys14, keys15, keys16, keys17, keys18, keys19, keys20, keys21, keys22, keys23, keys24, keys25, keys26, keys27].flatten = true := by decide +kernel
theorem ok : data.Ok data.wide srcBatchCoord :=
  data.ok_with data.wide srcBatchCoord (.inr A64.fast_eq) [keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10, keys11, keys12, keys13, keys14, keys15, keys16, keys17, keys18, keys19, keys20, keys21, keys22, keys23, keys24, keys25, keys26, keys27]
    (by simp only [List.forall_mem_cons, fns1, fns2, fns3, fns4, fns5, fns6, fns7, fns8, fns9, fns10, fns11, fns12, fns13, fns14, fns15, fns16, fns17, fns18, fns19, fns20, fns21, fns22, fns23, fns24, fns25, fns26, fns27]; simp) hfns rest hashers tabs entryInfos

end Threshold.Processor.BatchCoordA64
