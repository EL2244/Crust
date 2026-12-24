import Proof.Lanes.Step
import Isa.Sym.KernelCheck
/-! # The first pass in a form suited to evaluation by the kernel -/
namespace PQ.Lanes
set_option maxRecDepth 100000
kernelize runCmds
end PQ.Lanes
