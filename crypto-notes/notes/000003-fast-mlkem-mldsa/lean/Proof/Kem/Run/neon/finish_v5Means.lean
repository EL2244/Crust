import Proof.Kem.Run.neon.finish_v5Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem finish_v5_means : Means Code.kem_neon "fastpq_kem_finish_v5_neon" (jobs neon 64 [finishV 5]) :=
  finish_v5.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨finish_v5Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
