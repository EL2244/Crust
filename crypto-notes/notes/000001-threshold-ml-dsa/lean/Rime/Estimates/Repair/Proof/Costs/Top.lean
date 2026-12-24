import Rime.Estimates.Proof.Costs.Sums
import Rime.Estimates.Repair.Proof.Costs.Join
import Rime.Estimates.Repair.Proof.Costs.Key
import Rime.Estimates.Repair.Proof.Costs.KeyOwn
import Rime.Estimates.Repair.Proof.Costs.Shown
import Rime.Estimates.Repair.Proof.Costs.StepMask
import Rime.Estimates.Repair.Proof.Costs.StepMsis
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
theorem through {π : Bound.Route} (h : Weighed π) : Through π :=
  through_of (kinds h) (keyOwn h) sumsRich shownAided stepsFlags maskedSettles msisFree
theorem claims : Claims := through tested_weighed
end Rime.Estimates.Repair.Costs
