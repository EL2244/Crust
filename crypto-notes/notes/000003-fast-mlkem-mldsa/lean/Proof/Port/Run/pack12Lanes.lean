import Proof.Port.Run.pack12
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes pack12Lanes pack12.fn ((pack12 T).claim T)
theorem pack12_does : Does "fastpq_kem_pack12_portable" (jobs T 0 [pack12 T]) :=
  does (Job.gives (by decide +kernel)) pack12Lanes.met pack12.found pack12.own pack12.flat (by kernel_rfl) pack12.wf
end PQ.Kem.Portable
