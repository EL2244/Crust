import Proof.Port.Run.noise_prepare2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes noise_prepare2Lanes noise_prepare2.fn ((noisePrepare 2).claim T)
theorem noise_prepare2_does : Does "fastpq_kem_noise_prepare2_portable" (jobs T 0 [noisePrepare 2]) :=
  does (Job.gives (by decide +kernel)) noise_prepare2Lanes.met noise_prepare2.found noise_prepare2.own noise_prepare2.flat (by kernel_rfl) noise_prepare2.wf
end PQ.Kem.Portable
