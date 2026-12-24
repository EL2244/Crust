import Proof.Kem.Run.neon.to_orderLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem to_order_means : Means Code.kem_neon "fastpq_kem_to_order_neon" (jobs neon 64 [toOrder neon]) :=
  to_order.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨to_orderLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
