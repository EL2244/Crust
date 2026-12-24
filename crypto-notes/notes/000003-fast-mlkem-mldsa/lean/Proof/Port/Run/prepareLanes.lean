import Proof.Port.Run.prepare
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes prepareLanes prepare.fn ((prepare T).claim T)
theorem prepare_does : Does "fastpq_kem_prepare_portable" (jobs T 0 [prepare T]) :=
  does (Job.gives (by decide +kernel)) prepareLanes.met prepare.found prepare.own prepare.flat (by kernel_rfl) prepare.wf
end PQ.Kem.Portable
