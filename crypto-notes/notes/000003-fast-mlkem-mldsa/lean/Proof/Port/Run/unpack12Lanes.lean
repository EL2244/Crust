import Proof.Port.Run.unpack12
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes unpack12Lanes unpack12.fn ((unpack12).claim T)
theorem unpack12_does : Does "fastpq_kem_unpack12_portable" (jobs T 0 [unpack12]) :=
  does (Job.gives (by decide +kernel)) unpack12Lanes.met unpack12.found unpack12.own unpack12.flat (by kernel_rfl) unpack12.wf
end PQ.Kem.Portable
