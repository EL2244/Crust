import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine windows4 Code.dsa_windows "fastpq_dsa_windows4_neon" (windows (neon).target 160 4).sig
lanes windows4.c0 windows4.fn (windowsClaim 4)
lanes windows4.c1 windows4.fn (windowsClaim' (neon) 4)
theorem windows4.means : Means Code.dsa_windows "fastpq_dsa_windows4_neon" (windows (neon).target 160 4) :=
  windows4.routine (F := noCalls) (windows_done (by decide +kernel) windows4.c0.met windows4.c1.met)
end PQ.Dsa.neon
