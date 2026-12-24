import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine r0_87_0 Code.dsa_avx2 "fastpq_dsa_r0_87_avx2" (r0 (x86 8).target 64 mldsa87 5824).sig
end PQ.Dsa.avx2
