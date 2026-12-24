import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine hint65_0 Code.dsa_avx2 "fastpq_dsa_hint65_avx2" (hint (x86 8).target 64 mldsa65 0).sig
end PQ.Dsa.avx2
