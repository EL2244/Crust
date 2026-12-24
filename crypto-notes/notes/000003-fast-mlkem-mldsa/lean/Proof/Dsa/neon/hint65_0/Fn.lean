import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint65_0 Code.dsa_windows "fastpq_dsa_hint65_neon" (hint (neon).target 160 mldsa65 0).sig
end PQ.Dsa.neon
