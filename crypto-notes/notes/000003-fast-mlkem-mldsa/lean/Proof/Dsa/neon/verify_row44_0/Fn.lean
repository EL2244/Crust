import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine verify_row44_0 Code.dsa_neon "fastpq_dsa_verify_row44_neon" (verifyRow (neon).target 160 mldsa44 0).sig
end PQ.Dsa.neon
