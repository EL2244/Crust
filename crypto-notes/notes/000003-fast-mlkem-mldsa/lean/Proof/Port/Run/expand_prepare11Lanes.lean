import Proof.Port.Run.expand_prepare11
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes expand_prepare11Lanes expand_prepare11.fn ((expandPrepare 11).claim T)
theorem expand_prepare11_does : Does "fastpq_kem_expand_prepare11_portable" (jobs T 0 [expandPrepare 11]) :=
  does (Job.gives (by decide +kernel)) expand_prepare11Lanes.met expand_prepare11.found expand_prepare11.own expand_prepare11.flat (by kernel_rfl) expand_prepare11.wf
end PQ.Kem.Portable
