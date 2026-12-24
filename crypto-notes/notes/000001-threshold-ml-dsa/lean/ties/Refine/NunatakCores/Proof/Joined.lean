import Refine.NunatakCores.Proof.Batch.Safe
import Refine.NunatakCores.Proof.Joined.Coordinator
import Refine.NunatakCores.Proof.Joined.Party
/-! # Holders and the coordinator, with their batches -/
namespace Refine.NunatakCores.Proof.Joined
variable [nunatak_cores.Ext]

theorem joined_of (h : Prep.Safe) : Joined := ⟨runsOn_of h, leadsOn_of h⟩
theorem joined_holds : Joined := joined_of Prep.safe_holds

end Refine.NunatakCores.Proof.Joined
