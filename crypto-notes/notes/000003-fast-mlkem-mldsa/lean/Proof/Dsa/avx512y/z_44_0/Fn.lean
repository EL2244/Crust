import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine z_44_0 Code.dsa_avx512y "fastpq_dsa_z_44_avx512y" (z (x86 8).target 64 mldsa44 0).sig
end PQ.Dsa.avx512y
