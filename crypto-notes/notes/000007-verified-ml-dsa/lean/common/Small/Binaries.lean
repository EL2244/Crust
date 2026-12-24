import Small.Image
import OnBinary.Bin.BinX64
import OnBinary.Bin.BinA64
import Small.X64
import Small.A64
/-! The binaries (false: x86-64, true: AArch64). -/
open MlDsa MlDsa.Processor
namespace Small
def signer {ε : Type} (code : ε → Lang.Proc) : Bool → Binary ε
  | false => written X64.target BinX64.parts BinX64.stack BinX64.hooks BinX64.entries code
  | true => written A64.target BinA64.parts BinA64.stack BinA64.hooks BinA64.entries code
end Small
