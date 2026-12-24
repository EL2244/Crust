import Proof.Port.Run.decrypt2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes decrypt2Lanes decrypt2.fn (claim (decrypt 2 4))
theorem decrypt2_does : Does "fastpq_kem_decrypt2_portable" (jobs T 0 [decrypt 2 4]) :=
  does (squeezes (by decide +kernel)) decrypt2Lanes.met decrypt2.found decrypt2.own decrypt2.flat (by kernel_rfl) decrypt2.wf
end PQ.Kem.Portable
