import Refine.Nilas.Main
import Refine.Nilas.Proof.Direct
/-! # The solvers of the bounds on the code, as quantum programs -/
namespace Refine.Nilas
theorem codeSolvers : Direct.Solvers := Direct.solvers
theorem codeCuts : Direct.Cuts := Direct.cuts_of _root_.Nilas.solvers _root_.Nilas.U.solvers
end Refine.Nilas
