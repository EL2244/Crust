import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint_c44 Code.dsa_windows "fastpq_dsa_hint_c44_neon" (aims true 160 mldsa44.τ 2 1600 [.scratch 4096]).sig
lanes hint_c44.c0 hint_c44.fn (aimClaim mldsa44.τ 2)
theorem hint_c44.means : Means Code.dsa_windows "fastpq_dsa_hint_c44_neon" (aims true 160 mldsa44.τ 2 1600 [.scratch 4096]) :=
  hint_c44.routine (F := noCalls) (aims_done (by decide +kernel) hint_c44.c0.met)
end PQ.Dsa.neon
