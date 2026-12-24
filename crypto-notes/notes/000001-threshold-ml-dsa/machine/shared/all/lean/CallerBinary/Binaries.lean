import CallerBinary.Bin.ChecksX64
import CallerBinary.Bin.ChecksA64
import Processor.Image
/-! The binaries of the tests of the calling program (false: x86-64, true: AArch64). -/
namespace Threshold.Processor
def checks {ε : Type} (code : ε → Lang.Proc) : Bool → Binary ε
  | false => written Machine.x64 ChecksX64.parts ChecksX64.stack ChecksX64.hooks ChecksX64.entries code
  | true => written Machine.a64 ChecksA64.parts ChecksA64.stack ChecksA64.hooks ChecksA64.entries code
end Threshold.Processor
