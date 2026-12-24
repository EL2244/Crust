import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Model.Protocol
noncomputable section
namespace Rime.Estimates.Whole
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting}
abbrev Vk (G : Setting) := Party G → Option G.W.identity.VK
end Rime.Estimates.Whole
