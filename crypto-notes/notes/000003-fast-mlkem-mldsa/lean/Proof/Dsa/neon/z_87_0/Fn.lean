import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine z_87_0 Code.dsa_windows "fastpq_dsa_z_87_neon" (z (neon).target 160 mldsa87 0).sig
end PQ.Dsa.neon
