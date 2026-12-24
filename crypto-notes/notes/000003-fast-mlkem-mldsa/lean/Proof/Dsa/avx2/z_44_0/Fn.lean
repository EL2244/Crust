import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine z_44_0 Code.dsa_avx2 "fastpq_dsa_z_44_avx2" (z (x86 8).target 64 mldsa44 0).sig
end PQ.Dsa.avx2
