import CoordinatorBinary.BatchCoord.Bin.BatchCoordX64
import CoordinatorBinary.BatchCoord.Bin.BatchCoordA64
import Processor.Image
/-! The binaries of the coordinator of a batch (false: x86-64, true: AArch64). -/
namespace Threshold.Processor
def batchCoords {ε : Type} (code : ε → Lang.Proc) : Bool → Binary ε
  | false => written Machine.x64 BatchCoordX64.parts BatchCoordX64.stack BatchCoordX64.hooks BatchCoordX64.entries code
  | true => written Machine.a64 BatchCoordA64.parts BatchCoordA64.stack BatchCoordA64.hooks BatchCoordA64.entries code
end Threshold.Processor
