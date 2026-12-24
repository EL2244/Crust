import Proof.Kem.Run.neon.noise2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem noise2_means : Means Code.kem_neon "fastpq_kem_noise2_neon" (jobs neon 32 [noise2]) :=
  noise2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨noise2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
