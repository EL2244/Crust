import OnBinary.Bin.BinX64Data
import OnBinary.Src
import OnBinary.Kit
/-! The check of some functions. -/
open MlDsa MlDsa.Processor MlDsa.Processor.BinX64
namespace Small.BinX64
open Lang

def keys1 : List Nat := [130178083284601, 118083572688238, 7089056601673396836, 32485515276676711, 535793275652348254974835, 535793276225193813046131, 439737213803, 439956436072, 111567955914340, 126225985629339850264112236, 114802033976676]
theorem fns1 : keys1.all (data.fnOk (data.laid srcBin) srcBin) = true := by decide +kernel

end Small.BinX64
