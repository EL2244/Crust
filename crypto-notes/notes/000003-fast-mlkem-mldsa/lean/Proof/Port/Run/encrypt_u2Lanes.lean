import Proof.Port.Run.encrypt_u2
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes encrypt_u2Lanes encrypt_u2.fn (claim (encryptU 2 10))
theorem encrypt_u2_does : Does "fastpq_kem_encrypt_u2_portable" (jobs T 0 [encryptU 2 10]) :=
  does (squeezes (by decide +kernel)) encrypt_u2Lanes.met encrypt_u2.found encrypt_u2.own encrypt_u2.flat (by kernel_rfl) encrypt_u2.wf
end PQ.Kem.Portable
