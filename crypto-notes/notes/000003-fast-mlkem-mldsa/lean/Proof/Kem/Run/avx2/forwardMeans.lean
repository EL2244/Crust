import Proof.Kem.Run.avx2.forwardLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem forward_means : Means Code.kem_avx2 "fastpq_kem_forward_avx2" (jobs avx2 0 [forwardRest avx2]) :=
  forward.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨forwardLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
