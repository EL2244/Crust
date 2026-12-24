import Proof.Port.Run.encrypt_u3
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes encrypt_u3Lanes encrypt_u3.fn (claim (encryptU 3 10))
theorem encrypt_u3_does : Does "fastpq_kem_encrypt_u3_portable" (jobs T 0 [encryptU 3 10]) :=
  does (squeezes (by decide +kernel)) encrypt_u3Lanes.met encrypt_u3.found encrypt_u3.own encrypt_u3.flat (by kernel_rfl) encrypt_u3.wf
end PQ.Kem.Portable
