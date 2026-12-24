import Proof.Port.Run.decrypt3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes decrypt3Lanes decrypt3.fn (claim (decrypt 3 4))
theorem decrypt3_does : Does "fastpq_kem_decrypt3_portable" (jobs T 0 [decrypt 3 4]) :=
  does (squeezes (by decide +kernel)) decrypt3Lanes.met decrypt3.found decrypt3.own decrypt3.flat (by kernel_rfl) decrypt3.wf
end PQ.Kem.Portable
