import Proof.Lanes.Kernel
import Proof.Lanes.Piece
import Isa.Sym.KernelCheck
/-! # The comparison of small programs in a form suited to evaluation by the kernel -/
namespace PQ.Lanes
set_option maxRecDepth 100000
kernelize Lemma.check
end PQ.Lanes
