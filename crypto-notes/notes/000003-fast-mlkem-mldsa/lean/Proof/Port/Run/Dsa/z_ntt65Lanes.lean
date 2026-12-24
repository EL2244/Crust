import Proof.Port.Run.Dsa.z_ntt65
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes z_ntt65.c0 z_ntt65.fn (zNttClaim S mldsa65)
theorem z_ntt65.does : Does "fastpq_dsa_z_ntt65_portable" { (zNtt T 64 mldsa65) with sig := (gathered (zNtt T 64 mldsa65).sig) } :=
  Portable.does (zNtt_done (by decide +kernel) z_ntt65.c0.met) z_ntt65.found z_ntt65.own z_ntt65.flat (by kernel_rfl) z_ntt65.wf (by decide +kernel)
end PQ.Dsa.Portable
