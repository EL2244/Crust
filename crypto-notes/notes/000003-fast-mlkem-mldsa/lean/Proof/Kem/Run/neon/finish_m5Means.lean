import Proof.Kem.Run.neon.finish_m5Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem finish_m5_means : Means Code.kem_neon "fastpq_kem_finish_m5_neon" (jobs neon 16 [finishM 5]) :=
  finish_m5.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨finish_m5Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
