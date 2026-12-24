import Proof.Port.Run.encrypt_u4
import Proof.Port.KemGives
namespace PQ.Kem.Portable
lanes encrypt_u4Lanes encrypt_u4.fn (claim (encryptU 4 11))
theorem encrypt_u4_does : Does "fastpq_kem_encrypt_u4_portable" (jobs T 0 [encryptU 4 11]) :=
  does (squeezes (by decide +kernel)) encrypt_u4Lanes.met encrypt_u4.found encrypt_u4.own encrypt_u4.flat (by kernel_rfl) encrypt_u4.wf
end PQ.Kem.Portable
