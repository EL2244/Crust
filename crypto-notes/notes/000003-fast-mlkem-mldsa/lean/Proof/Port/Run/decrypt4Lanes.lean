import Proof.Port.Run.decrypt4
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes decrypt4Lanes decrypt4.fn (claim (decrypt 4 5))
theorem decrypt4_does : Does "fastpq_kem_decrypt4_portable" (jobs T 0 [decrypt 4 5]) :=
  does (squeezes (by decide +kernel)) decrypt4Lanes.met decrypt4.found decrypt4.own decrypt4.flat (by kernel_rfl) decrypt4.wf
end PQ.Kem.Portable
