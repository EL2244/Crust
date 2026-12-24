import Proof.Kem.Run.neon.to_factorLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem to_factor_means : Means Code.kem_neon "fastpq_kem_to_factor_neon" (jobs neon 64 [toFactor neon]) :=
  to_factor.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨to_factorLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
