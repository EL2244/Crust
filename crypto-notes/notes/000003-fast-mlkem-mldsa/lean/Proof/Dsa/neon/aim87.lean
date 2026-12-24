import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine aim87 Code.dsa_windows "fastpq_dsa_aim87_neon" (aims true 160 mldsa87.τ 1 512 []).sig
lanes aim87.c0 aim87.fn (aimClaim mldsa87.τ 1)
theorem aim87.means : Means Code.dsa_windows "fastpq_dsa_aim87_neon" (aims true 160 mldsa87.τ 1 512 []) :=
  aim87.routine (F := noCalls) (aims_done (by decide +kernel) aim87.c0.met)
end PQ.Dsa.neon
