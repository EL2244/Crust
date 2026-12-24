import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Small
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine aim65 Code.dsa_avx512y "fastpq_dsa_aim65_avx512y" (aims false 64 mldsa65.τ 1 512 []).sig
lanes aim65.c0 aim65.fn (aimClaim mldsa65.τ 1)
theorem aim65.means : Means Code.dsa_avx512y "fastpq_dsa_aim65_avx512y" (aims false 64 mldsa65.τ 1 512 []) :=
  aim65.routine (F := noCalls) (aims_done (by decide +kernel) aim65.c0.met)
end PQ.Dsa.avx512y
