import Rime.Proof.Costs.Join
import Rime.Proof.Costs.Key
import Rime.Proof.Costs.SessLate
import Rime.Proof.Costs.StepMask
import Rime.Proof.Costs.StepMsis
import Rime.Proof.Costs.StepOpen
import Rime.Proof.Costs.Sums
namespace Rime.Costs
theorem claims : Claims := claims_of kinds keyOwn triesFree sumsFree openSettles maskedSettles msisFree
end Rime.Costs
