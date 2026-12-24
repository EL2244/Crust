import Proof.Port.Run.Dsa.z_ntt44
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes z_ntt44.c0 z_ntt44.fn (zNttClaim S mldsa44)
theorem z_ntt44.does : Does "fastpq_dsa_z_ntt44_portable" { (zNtt T 64 mldsa44) with sig := (gathered (zNtt T 64 mldsa44).sig) } :=
  Portable.does (zNtt_done (by decide +kernel) z_ntt44.c0.met) z_ntt44.found z_ntt44.own z_ntt44.flat (by kernel_rfl) z_ntt44.wf (by decide +kernel)
end PQ.Dsa.Portable
