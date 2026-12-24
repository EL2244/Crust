import Refine.MoulinMajorityFull.Solvers.Coordinator.Proof.Bounds
import Refine.MoulinMajorityFull.Solvers.Coordinator.Proof.Limits
import Refine.MoulinMajorityFull.Solvers.Coordinator.Proof.Values
/-! # The bound on blame for the translated coordinator, read at circuits: the theorems -/
namespace Refine.MoulinMajorityFull
open Blame
theorem coordinator_from_kem (level : ℕ) : OnCode (FromKem level) := from_kem level
theorem coordinator_at_circuits (level : ℕ) : OnCode (AtCircuits level) := at_circuits level
theorem coordinator_within_stop (level : ℕ) : OnCode (WithinStop level) := within_stop level
theorem coordinator_values : Values := values
theorem coordinator_limits : OneSearch ∧ StopGrows ∧ Lifts := ⟨one_search, stop_grows, lifts⟩
end Refine.MoulinMajorityFull
