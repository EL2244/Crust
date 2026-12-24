import Proof.Port.Run.noise_ntt3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes noise_ntt3Lanes noise_ntt3.fn ((noiseNtt 3).claim T)
theorem noise_ntt3_does : Does "fastpq_kem_noise_ntt3_portable" (jobs T 0 [noiseNtt 3]) :=
  does (Job.gives (by decide +kernel)) noise_ntt3Lanes.met noise_ntt3.found noise_ntt3.own noise_ntt3.flat (by kernel_rfl) noise_ntt3.wf
end PQ.Kem.Portable
