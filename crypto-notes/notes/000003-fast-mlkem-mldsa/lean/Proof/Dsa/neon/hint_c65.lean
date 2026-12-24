import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint_c65 Code.dsa_windows "fastpq_dsa_hint_c65_neon" (aims true 160 mldsa65.τ 2 1600 [.scratch 4096]).sig
lanes hint_c65.c0 hint_c65.fn (aimClaim mldsa65.τ 2)
theorem hint_c65.means : Means Code.dsa_windows "fastpq_dsa_hint_c65_neon" (aims true 160 mldsa65.τ 2 1600 [.scratch 4096]) :=
  hint_c65.routine (F := noCalls) (aims_done (by decide +kernel) hint_c65.c0.met)
end PQ.Dsa.neon
