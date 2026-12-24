import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Forward
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine z_ntt44 Code.dsa_avx512 "fastpq_dsa_z_ntt44_avx512" (zNtt (x86 16).target 64 mldsa44).sig
lanes z_ntt44.c0 z_ntt44.fn (zNttClaim (x86 16) mldsa44)
theorem z_ntt44.means : Means Code.dsa_avx512 "fastpq_dsa_z_ntt44_avx512" (zNtt (x86 16).target 64 mldsa44) :=
  z_ntt44.routine (F := noCalls) (zNtt_done (by decide +kernel) z_ntt44.c0.met)
end PQ.Dsa.avx512
