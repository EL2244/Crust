import Proof.Kem.Run.neon.unpack12Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem unpack12_means : Means Code.kem_neon "fastpq_kem_unpack12_neon" (jobs neon 0 [unpack12]) :=
  unpack12.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨unpack12Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
