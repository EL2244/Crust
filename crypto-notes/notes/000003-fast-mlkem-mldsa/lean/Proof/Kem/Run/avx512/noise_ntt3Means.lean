import Proof.Kem.Run.avx512.noise_ntt3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem noise_ntt3_means : Means Code.kem_avx512 "fastpq_kem_noise_ntt3_avx512" (jobs avx512 8 [noiseNtt avx512 3]) :=
  noise_ntt3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨noise_ntt3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
