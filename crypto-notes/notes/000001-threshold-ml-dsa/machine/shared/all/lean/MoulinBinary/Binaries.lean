import MoulinBinary.Bin.MoulinX64
import MoulinBinary.Bin.MoulinA64
import Processor.Image
/-! The binaries (false: x86-64, true: AArch64). -/
namespace Threshold.Processor
def moulin {ε : Type} (code : ε → Lang.Proc) : Bool → Binary ε
  | false => written Machine.x64 MoulinX64.parts MoulinX64.stack MoulinX64.hooks MoulinX64.entries code
  | true => written Machine.a64 MoulinA64.parts MoulinA64.stack MoulinA64.hooks MoulinA64.entries code
end Threshold.Processor
