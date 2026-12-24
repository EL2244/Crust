import Proof.Kem.Run.avx2.compress10Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx2
theorem compress10_means : Means Code.kem_avx2 "fastpq_kem_compress10_avx2" (jobs avx2 0 [compressU 10]) :=
  compress10.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨compress10Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx2
