import Proof.Port.Run.encrypt_v3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes encrypt_v3Lanes encrypt_v3.fn (claim (encryptV 3 4))
theorem encrypt_v3_does : Does "fastpq_kem_encrypt_v3_portable" (jobs T 0 [encryptV 3 4]) :=
  does (squeezes (by decide +kernel)) encrypt_v3Lanes.met encrypt_v3.found encrypt_v3.own encrypt_v3.flat (by kernel_rfl) encrypt_v3.wf
end PQ.Kem.Portable
