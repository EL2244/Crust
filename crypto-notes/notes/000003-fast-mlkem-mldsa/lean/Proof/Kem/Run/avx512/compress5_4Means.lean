import Proof.Kem.Run.avx512.compress5_4Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem compress5_4_means : Means Code.kem_avx512 "fastpq_kem_compress5_avx512" (jobs avx512 8 [encryptV avx512 4 5]) :=
  compress5_4.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨compress5_4Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
