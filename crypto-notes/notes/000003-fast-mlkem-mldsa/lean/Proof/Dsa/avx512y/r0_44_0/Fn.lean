import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine r0_44_0 Code.dsa_avx512y "fastpq_dsa_r0_44_avx512y" (r0 (x86 8).target 64 mldsa44 3328).sig
end PQ.Dsa.avx512y
