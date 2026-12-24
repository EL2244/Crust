import Proof.Kem.Run.avx2.widen3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem widen3_means : Means Code.kem_avx2 "fastpq_kem_widen3_avx2" (jobs avx2 0 [widen 3]) :=
  widen3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨widen3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
