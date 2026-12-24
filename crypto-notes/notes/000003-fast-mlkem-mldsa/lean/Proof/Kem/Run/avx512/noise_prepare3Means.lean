import Proof.Kem.Run.avx512.noise_prepare3Lanes
import Proof.Kem.Join
namespace PQ.Kem.Run.avx512
theorem noise_prepare3_means : Means Code.kem_avx512 "fastpq_kem_noise_prepare3_avx512" (jobs avx512 8 [noisePrepare avx512 3]) :=
  noise_prepare3.routine (F := noCalls) (jobs_use (by decide +kernel) (List.forall_mem_cons.2 ⟨noise_prepare3Lanes.met, List.forall_mem_nil _⟩) (by decide +kernel) (by decide +kernel) _)
end PQ.Kem.Run.avx512
