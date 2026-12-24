import Proof.Port.Run.expand_prepare10
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes expand_prepare10Lanes expand_prepare10.fn ((expandPrepare 10).claim T)
theorem expand_prepare10_does : Does "fastpq_kem_expand_prepare10_portable" (jobs T 0 [expandPrepare 10]) :=
  does (Job.gives (by decide +kernel)) expand_prepare10Lanes.met expand_prepare10.found expand_prepare10.own expand_prepare10.flat (by kernel_rfl) expand_prepare10.wf
end PQ.Kem.Portable
