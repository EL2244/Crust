import NistP.Small.A64.Ends.Found384s
import NistP.Kernel.For.Returns
import NistP.Small.A64.Frame.Check
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
set_option maxRecDepth 100000

theorem frameWipe384s : (groups384s.all fun ms => framePasses machine machineQ setup384s quiet384s Dumps.sve384 ms wiping wipeRun) = true := by kernel_decide

end NistP.Small.A64
