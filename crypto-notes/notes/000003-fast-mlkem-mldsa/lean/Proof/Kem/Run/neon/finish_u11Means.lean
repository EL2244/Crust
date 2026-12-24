import Proof.Kem.Run.neon.finish_u11Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem finish_u11_means : Means Code.kem_neon "fastpq_kem_finish_u11_neon" (jobs neon 64 [finishU 11]) :=
  finish_u11.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨finish_u11Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
