import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine verify_row44_0 Code.dsa_wide "fastpq_dsa_verify_row44_wide" (verifyRow (neon).target 160 mldsa44 0).sig
end PQ.Dsa.wide
