import OnBinary.Bin.BinA64A1
import OnBinary.Bin.BinA64A2
import OnBinary.Bin.BinA64A3
import OnBinary.Bin.BinA64B
import OnBinary.Bin.BinA64C
/-! The image passes all checks. -/
open MlDsa MlDsa.Processor MlDsa.Processor.BinA64
namespace Small.BinA64
open Lang

theorem rest : data.restOk srcBin [keys1, keys2, keys3].flatten = true := by decide +kernel
theorem ok : data.Ok (data.laid srcBin) srcBin :=
  data.ok_on _ srcBin (.inr A64.fast_eq) [keys1, keys2, keys3]
    (by simp only [List.forall_mem_cons, fns1, fns2, fns3]; simp) hfns rest hashers tabs gates

end Small.BinA64
