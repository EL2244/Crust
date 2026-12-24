import Proof.Kem.Run.avx512.compress4_2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem compress4_2_means : Means Code.kem_avx512 "fastpq_kem_compress4_avx512" (jobs avx512 8 [encryptV avx512 2 4]) :=
  compress4_2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨compress4_2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
