import Proof.Port.Run.noise_ntt2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes noise_ntt2Lanes noise_ntt2.fn ((noiseNtt 2).claim T)
theorem noise_ntt2_does : Does "fastpq_kem_noise_ntt2_portable" (jobs T 0 [noiseNtt 2]) :=
  does (Job.gives (by decide +kernel)) noise_ntt2Lanes.met noise_ntt2.found noise_ntt2.own noise_ntt2.flat (by kernel_rfl) noise_ntt2.wf
end PQ.Kem.Portable
