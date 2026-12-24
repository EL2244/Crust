import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Model.Protocol
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common
variable {G : Setting}
theorem len_parties : (parties G).length ≤ G.n := by simp [parties]
end Rime.Estimates.Costs
