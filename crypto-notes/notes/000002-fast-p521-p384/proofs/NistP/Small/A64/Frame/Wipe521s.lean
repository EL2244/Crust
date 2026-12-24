import NistP.Small.A64.Ends.Found521s
import NistP.Kernel.For.Returns
import NistP.Small.A64.Frame.Check
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000

theorem frameWipe521s : (groups521s.all fun ms => framePasses machine machineQ setup521s quiet521s Dumps.sve521 ms wiping wipeRun) = true := by kernel_decide

end NistP.Small.A64
