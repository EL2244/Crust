import CallerBinary.Bin.ChecksA64A1
import CallerBinary.Bin.ChecksA64A2
import CallerBinary.Bin.ChecksA64A3
import CallerBinary.Bin.ChecksA64A4
import CallerBinary.Bin.ChecksA64A5
import CallerBinary.Bin.ChecksA64B
import CallerBinary.Bin.ChecksA64C
/-! The image passes all checks. -/
namespace Threshold.Processor.ChecksA64
open Small
open Lang

theorem rest : data.restOk srcChecks [keys1, keys2, keys3, keys4, keys5].flatten = true := by decide +kernel
theorem ok : data.Ok data.wide srcChecks :=
  data.ok_with data.wide srcChecks (.inr A64.fast_eq) [keys1, keys2, keys3, keys4, keys5]
    (by simp only [List.forall_mem_cons, fns1, fns2, fns3, fns4, fns5]; simp) hfns rest hashers tabs entryInfos

end Threshold.Processor.ChecksA64
