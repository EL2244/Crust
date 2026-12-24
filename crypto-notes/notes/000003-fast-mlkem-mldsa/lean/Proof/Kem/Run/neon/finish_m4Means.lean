import Proof.Kem.Run.neon.finish_m4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.neon
theorem finish_m4_means : Means Code.kem_neon "fastpq_kem_finish_m4_neon" (jobs neon 16 [finishM 4]) :=
  finish_m4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨finish_m4Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.neon
