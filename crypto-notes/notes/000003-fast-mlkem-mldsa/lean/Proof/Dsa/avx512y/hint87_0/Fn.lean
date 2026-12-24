import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine hint87_0 Code.dsa_avx512y "fastpq_dsa_hint87_avx512y" (hint (x86 8).target 64 mldsa87 0).sig
end PQ.Dsa.avx512y
