import Proof.Kem.Run.neon.noise3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem noise3_means : Means Code.kem_neon "fastpq_kem_noise3_neon" (jobs neon 0 [noise3]) :=
  noise3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨noise3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
