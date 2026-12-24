import Proof.Port.Run.encrypt_v2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes encrypt_v2Lanes encrypt_v2.fn (claim (encryptV 2 4))
theorem encrypt_v2_does : Does "fastpq_kem_encrypt_v2_portable" (jobs T 0 [encryptV 2 4]) :=
  does (squeezes (by decide +kernel)) encrypt_v2Lanes.met encrypt_v2.found encrypt_v2.own encrypt_v2.flat (by kernel_rfl) encrypt_v2.wf
end PQ.Kem.Portable
