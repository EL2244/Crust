import OnBinary.Bin.BinX64Data
import OnBinary.Src
import OnBinary.Kit
/-! The check of the hash functions. -/
open MlDsa MlDsa.Processor MlDsa.Processor.BinX64
namespace Small.BinX64
open Lang

theorem hfns : srcBin.H.all (fun x => data.hfnOk srcBin x.1) = true := by decide +kernel

end Small.BinX64
