import Proof.Kem.Run.avx512.noise_ntt2Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem noise_ntt2_means : Means Code.kem_avx512 "fastpq_kem_noise_ntt2_avx512" (jobs avx512 8 [noiseNtt avx512 2]) :=
  noise_ntt2.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨noise_ntt2Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
