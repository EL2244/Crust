import OnBinary.Bin.BinX64
import OnBinary.Bin.BinA64
import Processor.Stmt
/-! The binaries (false: x86-64, true: AArch64). -/
namespace MlDsa.Processor
def signer {ε : Type} (code : ε → Lang.Proc) : Bool → Binary ε
  | false => written Machine.x64 BinX64.parts BinX64.stack BinX64.hooks BinX64.entries code
  | true => written Machine.a64 BinA64.parts BinA64.stack BinA64.hooks BinA64.entries code
end MlDsa.Processor
