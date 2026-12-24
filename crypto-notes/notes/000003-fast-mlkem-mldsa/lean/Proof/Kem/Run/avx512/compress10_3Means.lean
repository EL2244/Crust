import Proof.Kem.Run.avx512.compress10_3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem compress10_3_means : Means Code.kem_avx512 "fastpq_kem_compress10_avx512" (jobs avx512 8 [encryptU avx512 3 10]) :=
  compress10_3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨compress10_3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
