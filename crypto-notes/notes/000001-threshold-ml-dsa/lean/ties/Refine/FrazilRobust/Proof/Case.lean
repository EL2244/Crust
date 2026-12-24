import Refine.FrazilRobust.Proof.Case.Held
import Refine.FrazilRobust.Proof.Batch
import Refine.FrazilRobust.Proof.Rows
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem holding_holds [Ext] : Holding := Parts.holding programs_holds nonces_holds deadCases_holds
end Refine.FrazilRobust.Proof
