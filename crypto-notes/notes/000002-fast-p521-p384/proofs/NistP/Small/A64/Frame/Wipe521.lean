import NistP.Small.A64.Ends.Found521
import NistP.Kernel.For.Returns
import NistP.Small.A64.Frame.Check
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000

theorem frameWipe521 : (groups521.all fun ms => framePasses base baseQ setup521 quiet521 Dumps.neon521 ms wiping wipeRun) = true := by kernel_decide

end NistP.Small.A64
