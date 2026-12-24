import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine verify_row87_0 Code.dsa_wide "fastpq_dsa_verify_row87_wide" (verifyRow (neon).target 160 mldsa87 0).sig
end PQ.Dsa.wide
