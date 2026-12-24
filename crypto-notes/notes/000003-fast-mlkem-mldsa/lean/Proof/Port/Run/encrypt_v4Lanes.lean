import Proof.Port.Run.encrypt_v4
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes encrypt_v4Lanes encrypt_v4.fn (claim (encryptV 4 5))
theorem encrypt_v4_does : Does "fastpq_kem_encrypt_v4_portable" (jobs T 0 [encryptV 4 5]) :=
  does (squeezes (by decide +kernel)) encrypt_v4Lanes.met encrypt_v4.found encrypt_v4.own encrypt_v4.flat (by kernel_rfl) encrypt_v4.wf
end PQ.Kem.Portable
