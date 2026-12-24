import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine hint87_0 Code.dsa_avx512 "fastpq_dsa_hint87_avx512" (hint (x86 16).target 64 mldsa87 0).sig
end PQ.Dsa.avx512
