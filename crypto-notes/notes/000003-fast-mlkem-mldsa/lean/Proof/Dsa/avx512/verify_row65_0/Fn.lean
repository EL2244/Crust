import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine verify_row65_0 Code.dsa_avx512 "fastpq_dsa_verify_row65_avx512" (verifyRow (x86 16).target 64 mldsa65 0).sig
end PQ.Dsa.avx512
