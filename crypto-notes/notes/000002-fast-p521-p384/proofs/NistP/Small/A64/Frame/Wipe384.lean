import NistP.Small.A64.Ends.Found384
import NistP.Kernel.For.Returns
import NistP.Small.A64.Frame.Check
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000

theorem frameWipe384 : (groups384.all fun ms => framePasses base baseQ setup384 quiet384 Dumps.neon384 ms wiping wipeRun) = true := by kernel_decide

end NistP.Small.A64
