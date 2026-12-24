import Proof.Kem.Run.avx512y.widen2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512y
theorem widen2_means : Means Code.kem_avx512y "fastpq_kem_widen2_avx512y" (jobs avx512y 0 [widen 2]) :=
  widen2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨widen2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512y
