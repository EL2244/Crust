import Proof.Kem.Run.avx512.compress11_4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem compress11_4_means : Means Code.kem_avx512 "fastpq_kem_compress11_avx512" (jobs avx512 8 [encryptU avx512 4 11]) :=
  compress11_4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨compress11_4Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
