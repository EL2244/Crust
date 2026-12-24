import Proof.Kem.Run.avx512y.forwardLanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem forward_means : Means Code.kem_avx512y "fastpq_kem_forward_avx512y" (jobs avx512y 0 [forwardRest avx512y]) :=
  forward.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨forwardLanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
