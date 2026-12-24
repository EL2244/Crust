import Proof.Kem.Run.neon.finish_v4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem finish_v4_means : Means Code.kem_neon "fastpq_kem_finish_v4_neon" (jobs neon 0 [finishV 4]) :=
  finish_v4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨finish_v4Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
