import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine windows2 Code.dsa_windows "fastpq_dsa_windows2_neon" (windows (neon).target 160 2).sig
lanes windows2.c0 windows2.fn (windowsClaim 2)
lanes windows2.c1 windows2.fn (windowsClaim' (neon) 2)
theorem windows2.means : Means Code.dsa_windows "fastpq_dsa_windows2_neon" (windows (neon).target 160 2) :=
  windows2.routine (F := noCalls) (windows_done (by decide +kernel) windows2.c0.met windows2.c1.met)
end PQ.Dsa.neon
