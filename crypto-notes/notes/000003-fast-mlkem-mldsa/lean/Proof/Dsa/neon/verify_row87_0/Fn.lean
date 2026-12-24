import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine verify_row87_0 Code.dsa_neon "fastpq_dsa_verify_row87_neon" (verifyRow (neon).target 160 mldsa87 0).sig
end PQ.Dsa.neon
