import Refine.Yedoma.Proof.Coordinator.Begun
import Refine.Yedoma.Proof.Batch
/-! # The claims on the coordinator -/
namespace Refine.Yedoma.Proof

theorem coordinatorFollows : CoordinatorFollows := coordinatorFollows_of watchFollows
theorem coordinatorReturns : CoordinatorReturns := coordinatorReturns_of watchReturns
theorem coordinatorRuns : CoordinatorRuns := coordinatorRuns_of coordinatorFollows coordinatorReturns
theorem signsBegun : SignsBegun := Coordinator.begun

end Refine.Yedoma.Proof
