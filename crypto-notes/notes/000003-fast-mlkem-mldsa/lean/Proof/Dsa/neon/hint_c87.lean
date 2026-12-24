import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint_c87 Code.dsa_windows "fastpq_dsa_hint_c87_neon" (aims true 160 mldsa87.τ 2 1600 [.scratch 4096]).sig
lanes hint_c87.c0 hint_c87.fn (aimClaim mldsa87.τ 2)
theorem hint_c87.means : Means Code.dsa_windows "fastpq_dsa_hint_c87_neon" (aims true 160 mldsa87.τ 2 1600 [.scratch 4096]) :=
  hint_c87.routine (F := noCalls) (aims_done (by decide +kernel) hint_c87.c0.met)
end PQ.Dsa.neon
