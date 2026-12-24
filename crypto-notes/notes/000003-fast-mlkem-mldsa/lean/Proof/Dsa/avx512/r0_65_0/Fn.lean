import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine r0_65_0 Code.dsa_avx512 "fastpq_dsa_r0_65_avx512" (r0 (x86 16).target 64 mldsa65 4160).sig
end PQ.Dsa.avx512
