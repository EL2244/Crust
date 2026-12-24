import Proof.Port.Run.noise_prepare3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes noise_prepare3Lanes noise_prepare3.fn ((noisePrepare 3).claim T)
theorem noise_prepare3_does : Does "fastpq_kem_noise_prepare3_portable" (jobs T 0 [noisePrepare 3]) :=
  does (Job.gives (by decide +kernel)) noise_prepare3Lanes.met noise_prepare3.found noise_prepare3.own noise_prepare3.flat (by kernel_rfl) noise_prepare3.wf
end PQ.Kem.Portable
